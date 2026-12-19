module

public import Lean
public import Plister.Class

public section

namespace Plister.Deriving

open Lean Elab Command Term Meta

private def isOptionExpr (e : Expr) : Bool :=
  e.isAppOfArity ``Option 1

/-- Derive `ToPlist` for a `structure` or simple `inductive` type. -/
private def mkToPlistInstance (declName : Name) : CommandElabM Bool := do
  let env ← getEnv
  let indVal ← getConstInfoInduct declName
  if indVal.isRec then
    return false
  let typeIdent := mkIdent declName
  if isStructure env declName then
    let fields := getStructureFieldsFlattened env declName (includeSubobjectFields := false)
    let mut entriesExpr : TSyntax `term ← `((#[] : Array (String × Plister.Plist)))
    for field in fields do
      let fieldNameStr := Syntax.mkStrLit field.toString
      let proj := mkIdent (declName ++ field)
      let fieldInfo ← getConstInfo (declName ++ field)
      let isOpt ← liftTermElabM do
        forallTelescopeReducing fieldInfo.type fun _ body =>
          return isOptionExpr body
      if isOpt then
        entriesExpr ← `(
          match ($proj x) with
          | some v => ($entriesExpr).push ($fieldNameStr, Plister.toPlist v)
          | none => $entriesExpr)
      else
        entriesExpr ← `(($entriesExpr).push ($fieldNameStr, Plister.toPlist ($proj x)))
    let cmd ← `(command|
      instance : Plister.ToPlist $typeIdent where
        toPlist x := Plister.Plist.dict $entriesExpr)
    elabCommand cmd
    return true
  else
    let mut alts : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
    for ctorName in indVal.ctors do
      let ctorInfo ← getConstInfoCtor ctorName
      let ctorShort := ctorName.eraseMacroScopes.getString!
      let ctorStr := Syntax.mkStrLit ctorShort
      let ctorIdent := mkIdent ctorName
      if ctorInfo.numFields == 0 then
        let alt ← `(Lean.Parser.Term.matchAltExpr| | $ctorIdent => Plister.Plist.string $ctorStr)
        alts := alts.push alt
      else
        let mut argIdents : Array (TSyntax `term) := #[]
        let mut argElems : Array (TSyntax `term) := #[]
        for i in [0:ctorInfo.numFields] do
          let v := mkIdent (Name.mkSimple s!"a{i}")
          argIdents := argIdents.push v
          argElems := argElems.push (← `(Plister.toPlist $v))
        let pat ← `($ctorIdent $argIdents*)
        let rhs ←
          if ctorInfo.numFields == 1 then
            let e0 := argElems[0]!
            `(Plister.Plist.dict #[("tag", Plister.Plist.string $ctorStr), ("value", $e0)])
          else
            `(Plister.Plist.dict #[("tag", Plister.Plist.string $ctorStr), ("values", Plister.Plist.array #[$argElems,*])])
        let alt ← `(Lean.Parser.Term.matchAltExpr| | $pat => $rhs)
        alts := alts.push alt
    let cmd ← `(command|
      instance : Plister.ToPlist $typeIdent where
        toPlist x := match x with $alts:matchAlt*)
    elabCommand cmd
    return true

/-- Derive `FromPlist` for a `structure` or simple `inductive` type. -/
private def mkFromPlistInstance (declName : Name) : CommandElabM Bool := do
  let env ← getEnv
  let indVal ← getConstInfoInduct declName
  if indVal.isRec then
    return false
  let typeIdent := mkIdent declName
  if isStructure env declName then
    let fields := getStructureFieldsFlattened env declName (includeSubobjectFields := false)
    let ctorIdent := mkIdent (getStructureCtor env declName).name
    let mut argVars : Array (TSyntax `term) := #[]
    let mut fieldSpecs : Array (Ident × String × Bool) := #[]
    for field in fields do
      let varIdent := mkIdent (Name.mkSimple s!"f_{field}")
      let fieldInfo ← getConstInfo (declName ++ field)
      let isOpt ← liftTermElabM do
        forallTelescopeReducing fieldInfo.type fun _ body =>
          return isOptionExpr body
      argVars := argVars.push varIdent
      fieldSpecs := fieldSpecs.push (varIdent, field.toString, isOpt)
    let mut body : TSyntax `term ← `(Except.ok ($ctorIdent $argVars* : $typeIdent))
    for (varIdent, fieldName, isOpt) in fieldSpecs.reverse do
      let fieldNameStr := Syntax.mkStrLit fieldName
      if isOpt then
        body ← `(Except.bind (p.getAsOpt? $fieldNameStr) fun $varIdent => $body)
      else
        body ← `(Except.bind (p.getAs? $fieldNameStr) fun $varIdent => $body)
    let cmd ← `(command|
      instance : Plister.FromPlist $typeIdent where
        fromPlist? p := $body)
    elabCommand cmd
    return true
  else
    let mut nullaryAlts : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
    let mut taggedAlts : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
    for ctorName in indVal.ctors do
      let ctorInfo ← getConstInfoCtor ctorName
      let ctorShort := ctorName.eraseMacroScopes.getString!
      let ctorStr := Syntax.mkStrLit ctorShort
      let ctorIdent := mkIdent ctorName
      if ctorInfo.numFields == 0 then
        let alt ← `(Lean.Parser.Term.matchAltExpr| | $ctorStr => Except.ok $ctorIdent)
        nullaryAlts := nullaryAlts.push alt
      else if ctorInfo.numFields == 1 then
        let alt ← `(Lean.Parser.Term.matchAltExpr|
          | $ctorStr => Except.bind (p.getAs? "value") fun v => Except.ok ($ctorIdent v))
        taggedAlts := taggedAlts.push alt
      else
        let mut argIdents : Array (TSyntax `term) := #[]
        for i in [0:ctorInfo.numFields] do
          argIdents := argIdents.push (mkIdent (Name.mkSimple s!"a{i}"))
        let mut decodeBody : TSyntax `term ← `(Except.ok ($ctorIdent $argIdents*))
        for idx in (List.range ctorInfo.numFields).reverse do
          let v := mkIdent (Name.mkSimple s!"a{idx}")
          let idxLit := Syntax.mkNumLit (toString idx)
          decodeBody ← `(Except.bind (Plister.fromPlist? (vals[$idxLit]!)) fun $v => $decodeBody)
        let numLit := Syntax.mkNumLit (toString ctorInfo.numFields)
        let alt ← `(Lean.Parser.Term.matchAltExpr|
          | $ctorStr =>
              Except.bind (p.getAs? "values") fun (vals : Array Plister.Plist) =>
                if vals.size != $numLit then
                  Except.error (.invalidValue $ctorStr s!"expected {$numLit} fields, got {vals.size}")
                else
                  $decodeBody)
        taggedAlts := taggedAlts.push alt
    let typeStr := Syntax.mkStrLit declName.toString
    let fallbackStr ← `(Lean.Parser.Term.matchAltExpr| | other => Except.error (.invalidValue $typeStr s!"unknown constructor tag {repr other}"))
    nullaryAlts := nullaryAlts.push fallbackStr
    taggedAlts := taggedAlts.push fallbackStr
    let cmd ← `(command|
      instance : Plister.FromPlist $typeIdent where
        fromPlist? p :=
          match p with
          | .string s => match s with $nullaryAlts:matchAlt*
          | .dict _ =>
              Except.bind (p.getAs? "tag") fun (tag : String) =>
                match tag with $taggedAlts:matchAlt*
          | other => Except.error (.typeMismatch "string or dict" other.typeName))
    elabCommand cmd
    return true

private def mkToPlistHandler (declNames : Array Name) : CommandElabM Bool := do
  if declNames.size != 1 then return false
  mkToPlistInstance declNames[0]!

private def mkFromPlistHandler (declNames : Array Name) : CommandElabM Bool := do
  if declNames.size != 1 then return false
  mkFromPlistInstance declNames[0]!

initialize
  registerDerivingHandler ``Plister.ToPlist mkToPlistHandler
  registerDerivingHandler ``Plister.FromPlist mkFromPlistHandler

end Plister.Deriving
