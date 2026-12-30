import Std.Data.HashMap

/-!
# The records of a unit

`lyr`'s export writes one line for each record that the kernel is about to see. This file
reads them and nothing else. Whatever it does not know is an error: a line of another
form, an address out of order, a text behind the verdict.
-/

namespace Recheck

/-- One record of the arena: twenty bytes at an address. -/
structure Rec where
  addr : Nat
  tag : Nat
  obligation : Nat
  marks : Nat
  pos : Nat
  x : Nat
  y : Nat
  z : Nat
  deriving Repr, Inhabited

/-- What the kernel of Lyren said about the same records. -/
inductive Verdict where
  | accepted
  | rejected (code pos : Nat)
  deriving Repr, BEq

structure Dump where
  textLength : Nat
  recs : Array Rec
  index : Std.HashMap Nat Rec
  stop : Nat
  kernel : Verdict
  /-- Optional spelling table populated by `lyren export 1` (maps synthetic name/ctor
  record addresses directly to their emitted names). -/
  names : Std.HashMap Nat String := {}

/-- Where `check_with_policy` in `declarations.lyr` puts the first record. -/
def firstRecord (textLength : Nat) : Nat :=
  if textLength < 65536 then 65620 else 65620 + (textLength - 65516) / 20 * 20

private def numbers (line : String) : Option (List Nat) :=
  (line.splitOn " ").mapM fun word =>
    if word.isEmpty || !word.all Char.isDigit then none else word.toNat?

private def readRecords (base : Nat) :
    List String → Array Rec → Std.HashMap Nat Rec → Except String (Array Rec × Std.HashMap Nat Rec × List String)
  | [], _, _ => .error "the records have no end"
  | line :: rest, recs, index =>
    if line.startsWith "end " then .ok (recs, index, line :: rest)
    else match numbers line with
      | some [addr, tag, obligation, marks, pos, x, y, z] =>
        if addr != base + 20 * recs.size then
          .error s!"the record at {addr} is out of order"
        else if tag ≥ 256 || obligation ≥ 256 || marks ≥ 256 then
          .error s!"the record at {addr} has a byte above 255"
        else
          let r : Rec := { addr, tag, obligation, marks, pos, x, y, z }
          readRecords base rest (recs.push r) (index.insert addr r)
      | _ => .error s!"unknown line: {line}"

def parseDump (s : String) : Except String Dump := do
  let lines := s.splitOn "\n"
  let lines ← match lines with
    | "lyren records 0" :: rest => pure rest
    | _ => throw "this is no export of the records of version 0"
  let (textLength, lines) ← match lines with
    | first :: rest =>
      match (if first.startsWith "text " then numbers (first.drop 5).copy else none) with
      | some [n] => pure (n, rest)
      | _ => throw s!"unknown line: {first}"
    | [] => throw "the export ends before the length of the text"
  let base := firstRecord textLength
  let (recs, index, lines) ← readRecords base lines #[] {}
  let (stop, lines) ← match lines with
    | first :: rest =>
      match (if first.startsWith "end " then numbers (first.drop 4).copy else none) with
      | some [n] => pure (n, rest)
      | _ => throw s!"unknown line: {first}"
    | [] => throw "the records have no end"
  if stop != base + 20 * recs.size then
    throw s!"the records end at {base + 20 * recs.size} and not at {stop}"
  let (kernel, lines) ← match lines with
    | "kernel accepted" :: rest => pure (Verdict.accepted, rest)
    | first :: rest =>
      match (if first.startsWith "kernel rejected " then numbers (first.drop 16).copy else none) with
      | some [code, pos] => pure (Verdict.rejected code pos, rest)
      | _ => throw s!"unknown line: {first}"
    | [] => throw "the export has no verdict of the kernel"
  match lines with
  | [] | [""] => pure { textLength, recs, index, stop, kernel }
  | first :: _ => throw s!"a line behind the verdict: {first}"

end Recheck
