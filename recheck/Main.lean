import Recheck.Check
import Recheck.Show
import Recheck.F1Bridge
import Recheck.F2Bridge
import Recheck.ExportV1

/-!
`recheck [--claims] [--f1] [--f1-fuel N] RECORDS [TEXT]` checks the records that `lyr`'s
export wrote for one unit, and says what became of each declaration. `TEXT` is the source
of the unit. It is read for the names alone. With `--claims` each declaration that checks
is followed by what it states, written out from the records for a reader.

With `--f1`, the unit is translated into `LyrenSoundness.F1.Sig` and checked by the
verified F1 checker (`LyrenSoundness.F1.checkUnit`), which produces a Lean proof of
`WfUnit` (and hence consistency via `LyrenSoundness.F1.checker_consistent`).

The last line is the verdict and the status says the same: `accepted` / `verified` (0),
`rejected` (1), `unsupported` (2) for a unit with a part that this checker has no rule
for, `limit` (3), and 4 for records that cannot be read.
-/

open Recheck

def spelling (d : Dump) (text : Option ByteArray) (name : Nat) : String :=
  match ({ dump := d, text } : Shown).spelling name with
  | some s => s
  | none => match d.index[name]? with
    | some r => s!"@{r.pos}"
    | none => "_"

private def parseArgs : List String → Bool × Bool × Bool × Nat × List String
  | [] => (false, false, false, 120, [])
  | "--claims" :: rest =>
    let (_, f1, f2, fuel, pos) := parseArgs rest
    (true, f1, f2, fuel, pos)
  | "--f1" :: rest =>
    let (cl, _, f2, fuel, pos) := parseArgs rest
    (cl, true, f2, fuel, pos)
  | "--f2" :: rest =>
    let (cl, f1, _, fuel, pos) := parseArgs rest
    (cl, f1, true, fuel, pos)
  | "--f1-fuel" :: nStr :: rest =>
    let (cl, f1, f2, defaultFuel, pos) := parseArgs rest
    (cl, f1, f2, nStr.toNat?.getD defaultFuel, pos)
  | a :: rest =>
    let (cl, f1, f2, fuel, pos) := parseArgs rest
    (cl, f1, f2, fuel, a :: pos)

def main (args : List String) : IO UInt32 := do
  let (claims, f1Mode, f2Mode, f1Fuel, posArgs) := parseArgs args
  let (path, textPath) ← match posArgs with
    | [path] => pure (path, none)
    | [path, text] => pure (path, some text)
    | _ =>
      IO.eprintln "usage: recheck [--claims] [--f1] [--f2] [--f1-fuel N] RECORDS [TEXT]"
      return 4
  let d ← match parseAnyDump (← IO.FS.readFile path) with
    | .ok d => pure d
    | .error why =>
      IO.eprintln s!"recheck: {why}"
      return 4
  if f2Mode then
    IO.println (match d.kernel with
      | .accepted => "kernel accepted"
      | .rejected code pos => s!"kernel rejected E{code}@{pos}")
    match F2Bridge.verifyDump d 20000000 with
    | .verified decls _ =>
      IO.println s!"f2 declarations: {decls.length}"
      IO.println "f2 verified"
      return 0
    | .rejected why =>
      IO.println s!"f2 rejected: {why}"
      return 1
    | .unsupported why =>
      IO.println s!"f2 unsupported: {why}"
      return 2
    | .limit =>
      IO.println "f2 limit"
      return 3
  if f1Mode then
    IO.println (match d.kernel with
      | .accepted => "kernel accepted"
      | .rejected code pos => s!"kernel rejected E{code}@{pos}")
    match F1Bridge.verifyDump d 20000000 f1Fuel with
    | .verified sig _ =>
      IO.println s!"f1 declarations: {sig.length}"
      IO.println "f1 verified"
      return 0
    | .rejected why =>
      IO.println s!"f1 rejected: {why}"
      return 1
    | .unsupported why =>
      IO.println s!"f1 unsupported: {why}"
      return 2
    | .limit =>
      IO.println "f1 limit"
      return 3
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
