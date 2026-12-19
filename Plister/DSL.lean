module

public import Plister.Value
public import Plister.Class

public section

namespace Plister.DSL

declare_syntax_cat plist_val
declare_syntax_cat plist_entry

syntax ident : plist_val
syntax str : plist_val
syntax num : plist_val
syntax "-" num : plist_val
syntax scientific : plist_val
syntax "-" scientific : plist_val
syntax "[" plist_val,* "]" : plist_val
syntax "{" plist_entry,* "}" : plist_val
syntax "$(" term ")" : plist_val

syntax str ":" plist_val : plist_entry
syntax ident ":" plist_val : plist_entry
syntax "$(" term ")" ":" plist_val : plist_entry

/-- Build a `Plister.Plist` literal using ergonomic JSON-like syntax.
Identifiers (including `true`, `false`, or Lean variables in scope) and `$(expr)` are
converted via `Plister.toPlist`. -/
syntax "plist%" plist_val : term

macro_rules
  | `(plist% $id:ident) => `(Plister.toPlist $id)
  | `(plist% $s:str) => `(Plister.Plist.string $s)
  | `(plist% $n:num) => `(Plister.Plist.int ($n : Int))
  | `(plist% -$n:num) => `(Plister.Plist.int (-($n : Int)))
  | `(plist% $f:scientific) => `(Plister.Plist.real ($f : Float))
  | `(plist% -$f:scientific) => `(Plister.Plist.real (-($f : Float)))
  | `(plist% [$[$xs:plist_val],*]) =>
      `(Plister.Plist.array #[$[plist% $xs],*])
  | `(plist% {$[$es:plist_entry],*}) => do
      let pairs ← es.mapM fun
        | `(plist_entry| $k:str : $v:plist_val) => `(($k, plist% $v))
        | `(plist_entry| $k:ident : $v:plist_val) =>
            let ks := Lean.Syntax.mkStrLit k.getId.toString
            `(($ks, plist% $v))
        | `(plist_entry| $($k:term) : $v:plist_val) => `((($k : String), plist% $v))
        | _ => Lean.Macro.throwUnsupported
      `(Plister.Plist.dict #[$pairs,*])
  | `(plist% $($t:term)) => `(Plister.toPlist $t)

end Plister.DSL
