import Recheck.Check
import Recheck.Show

/-!
`recheck [--claims] RECORDS [TEXT]` checks the records that `lyr`'s export wrote for one unit, and
says what became of each declaration. `TEXT` is the source of the unit. It is read for the
names alone. With `--claims` each declaration that checks is followed by what it states,
written out from the records for a reader.

The last line is the verdict and the status says the same: `accepted` (0), `rejected`
(1), `unsupported` (2) for a unit with a part that this checker has no rule for, `limit`
(3), and 4 for records that cannot be read.
-/

open Recheck

def spelling (d : Dump) (text : Option ByteArray) (name : Nat) : String :=
  match ({ dump := d, text } : Shown).spelling name with
  | some s => s
  | none => match d.index[name]? with
    | some r => s!"@{r.pos}"
    | none => "_"

def main (args : List String) : IO UInt32 := do
  let claims := args.contains "--claims"
  let args := args.filter (· != "--claims")
  let (path, textPath) ← match args with
    | [path] => pure (path, none)
    | [path, text] => pure (path, some text)
    | _ =>
      IO.eprintln "usage: recheck [--claims] RECORDS [TEXT]"
      return 4
  let d ← match parseDump (← IO.FS.readFile path) with
    | .ok d => pure d
    | .error why =>
      IO.eprintln s!"recheck: {why}"
      return 4
  let text ← match textPath with
    | some p => some <$> IO.FS.readBinFile p
    | none => pure none
  let report := checkUnit d 20000000
  let mut rejected := false
  let mut unsupported := false
  let mut limit := false
  for line in report.lines do
    let name := spelling d text line.name
    match line.outcome with
    | .ok =>
      IO.println s!"ok {line.kind} {name}"
      if claims && line.claim != 0 then
        IO.println s!"  {name} : {({ dump := d, text } : Shown).term line.claim 400}"
    | .unsupported why =>
      unsupported := true
      IO.println s!"unsupported {line.kind} {name}: {why}"
    | .rejected why =>
      rejected := true
      IO.println s!"rejected {line.kind} {name}: {why}"
    | .limit =>
      limit := true
      IO.println s!"limit {line.kind} {name}"
  IO.println s!"calls {report.calls} not replayed"
  IO.println (match d.kernel with
    | .accepted => "kernel accepted"
    | .rejected code pos => s!"kernel rejected E{code}@{pos}")
  if rejected then
    IO.println "recheck rejected"
    return 1
  if limit then
    IO.println "recheck limit"
    return 3
  if unsupported then
    IO.println "recheck unsupported"
    return 2
  IO.println "recheck accepted"
  return 0
