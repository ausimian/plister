module

public import Plister

public section

namespace Tests

structure TestRunner where
  passed : Nat := 0
  failed : Nat := 0

def assertEq [BEq α] [Repr α] (name : String) (actual expected : α) : StateT TestRunner IO Unit := do
  if actual == expected then
    modify fun s => { s with passed := s.passed + 1 }
  else
    IO.println s!"FAIL [{name}]:\n  expected: {repr expected}\n  actual:   {repr actual}"
    modify fun s => { s with failed := s.failed + 1 }

def assertTrue (name : String) (cond : Bool) (detail : String := "") : StateT TestRunner IO Unit := do
  if cond then
    modify fun s => { s with passed := s.passed + 1 }
  else
    IO.println s!"FAIL [{name}]: {detail}"
    modify fun s => { s with failed := s.failed + 1 }

def assertOk [Repr ε] (name : String) (r : Except ε α) (k : α → StateT TestRunner IO Unit) :
    StateT TestRunner IO Unit := do
  match r with
  | .ok v => k v
  | .error e =>
      IO.println s!"FAIL [{name}]: unexpected error: {repr e}"
      modify fun s => { s with failed := s.failed + 1 }

def assertErr (name : String) (r : Except ε α) (check : ε → Bool := fun _ => true) :
    StateT TestRunner IO Unit := do
  match r with
  | .error e =>
      if check e then
        modify fun s => { s with passed := s.passed + 1 }
      else
        IO.println s!"FAIL [{name}]: error did not satisfy predicate"
        modify fun s => { s with failed := s.failed + 1 }
  | .ok _ =>
      IO.println s!"FAIL [{name}]: expected error, got ok"
      modify fun s => { s with failed := s.failed + 1 }

end Tests
