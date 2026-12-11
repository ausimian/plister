import Tests.Harness
import Tests.BinaryTests
import Tests.XmlTests
import Tests.ClassAndDslTests
import Tests.PropertyTests
import Tests.PlutilDiff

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
