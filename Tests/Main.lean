module

public import Tests.Harness
public import Tests.BinaryTests
public import Tests.XmlTests
public import Tests.ClassAndDslTests
public import Tests.PropertyTests
public import Tests.PlutilDiff

public section

def main : IO UInt32 := do
  let runAll : StateT Tests.TestRunner IO Unit := do
    Tests.BinaryTests.run
    Tests.XmlTests.run
    Tests.ClassAndDslTests.run
    Tests.PropertyTests.run
    Tests.PlutilDiff.run
  let (_, res) ← runAll.run {}
  IO.println s!"plister tests: {res.passed} passed, {res.failed} failed"
  if res.failed == 0 then
    return 0
  else
    return 1
