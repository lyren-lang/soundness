import Recheck.Records

/-!
# The statements, for a reader

What a declaration states, written out from the same records that the checker reads.
Nothing here is checked and nothing is trusted: it is for a person to see which claims
the verdict is about. A name comes from the text if there is one, and is the address of
its record if not.
-/

namespace Recheck

structure Shown where
  dump : Dump
  text : Option ByteArray

/-- The spelling of a name: checks the export-v1 spelling table first, then falls back
to the record's slice in the source text. -/
def Shown.spelling (s : Shown) (name : Nat) : Option String :=
  match s.dump.names[name]? with
  | some sp => if sp == "_" then none else some sp
  | none =>
    match s.dump.index[name]?, s.text with
    | some r, some bytes =>
      if r.x = 0 || r.pos + r.x > bytes.size then none
      else String.fromUTF8? (bytes.extract r.pos (r.pos + r.x))
    | _, _ => none

/-- The name of a key: the name that it was written with, and its address apart from
other keys of that name. -/
def Shown.key (s : Shown) (addr : Nat) : String :=
  match s.dump.index[addr]? with
  | some r =>
    match s.spelling r.z with
    | some name => name
    | none => s!"_{addr}"
  | none => s!"_{addr}"

def Shown.named (s : Shown) (name fallback : Nat) : String :=
  match s.spelling name with
  | some n => n
  | none => s!"@{fallback}"

partial def Shown.nat (s : Shown) (n : Nat) : Nat :=
  if n < 1000000000 then n
  else match s.dump.index[n - 1000000000]? with
    | some cell => cell.x % 1000000000 + 1000000000 * s.nat cell.y
    | none => n

mutual

partial def Shown.dim (s : Shown) (addr : Nat) : String :=
  if addr = 0 then "0"
  else match s.dump.index[addr]? with
    | some r =>
      let cell := s.atoms r.x
      let cell := if cell.isEmpty then "1" else " ∧ ".intercalate cell
      if r.y = 0 then cell else s!"{cell} ∨ {s.dim r.y}"
    | none => s!"?{addr}"

partial def Shown.atoms (s : Shown) (addr : Nat) : List String :=
  if addr = 0 then []
  else match s.dump.index[addr]? with
    | some r => ((if r.y = 1 then "" else "¬") ++ s.key r.x) :: s.atoms r.z
    | none => [s!"?{addr}"]

/-- A term in the way of Lyren's display, with more parentheses. -/
partial def Shown.term (s : Shown) (addr : Nat) (fuel : Nat) : String :=
  if fuel = 0 then "…" else
  let go := fun a => s.term a (fuel - 1)
  let list := fun (first : Nat) =>
    let rec walk (a : Nat) (n : Nat) : List String :=
      if a < 3 || n = 0 then [] else
      match s.dump.index[a]? with
      | some r => go r.x :: walk r.y (n - 1)
      | none => []
    walk first 64
  match s.dump.index[addr]? with
  | none => s!"?{addr}"
  | some r =>
    match r.tag with
    | 1 => s.key addr
    | 2 => toString (s.nat r.x)
    | 3 => s!"type {s.level r.x}"
    | 4 => "level"
    | 5 => "u32"
    | 6 => "bool"
    | 7 => "true"
    | 8 => "false"
    | 34 => "nat"
    | 35 => "usage"
    | 10 =>
      match s.dump.index[r.y]? with
      | some arg =>
        if arg.tag = 15 || arg.tag = 16 then s!"({go r.x} {s.level r.y})" else s!"({go r.x} {go r.y})"
      | none => s!"({go r.x} ?{r.y})"
    | 11 =>
      match s.dump.index[r.z]? with
      | some cod =>
        if cod.tag = 94 then s!"(∀ ({s.key r.x} : {go r.y}) -> {go cod.x} / …)"
        else if (s.dump.index[r.x]?.bind fun k => s.spelling k.z).isNone then
          s!"({go r.y} -> {go r.z})"
        else s!"(∀ ({s.key r.x} : {go r.y}) -> {go r.z})"
      | none => s!"(∀ ({s.key r.x} : {go r.y}) -> ?{r.z})"
    | 17 => s!"(∀ ({s.key r.x} : level) -> {go r.z})"
    | 12 => s!"(| ({s.key r.x} : {go r.y}) -> {go r.z})"
    | 46 => s!"({s.key r.x} : {go r.y}, {go r.z})"
    | 47 => s!"({go r.x}, {go r.y})"
    | 48 => s!"{go r.x}.{r.y}"
    | 36 =>
      if r.z = 0 then (if r.x = 0 then s!"(refl {go r.y})" else s!"?{addr}")
      else match s.dump.index[r.x]? with
        | some c =>
          if c.tag = 64 then s!"(path {go r.x} {go r.y} {go r.z})" else s!"({go r.y} = {go r.z})"
        | none => s!"?{addr}"
    | 39 => s!"(elim {go r.x} {go r.y} {go r.z})"
    | 49 => s.named r.z addr
    | 50 =>
      match s.dump.names[addr]? with
      | some sp => if sp == "_" then s!"@{addr}" else sp
      | none =>
        s.named 0 addr |> fun fallback =>
          match s.text with
          | some bytes =>
            -- A constructor has its name at its place in the text.
            let rec word (i : Nat) (n : Nat) : Nat :=
              if n = 0 || i ≥ bytes.size then i
              else
                let c := bytes[i]!
                if (c ≥ 48 && c ≤ 57) || (c ≥ 65 && c ≤ 90) || (c ≥ 97 && c ≤ 122) || c = 95 || c ≥ 128 then word (i + 1) (n - 1) else i
            let stop := word r.pos 64
            match String.fromUTF8? (bytes.extract r.pos stop) with
            | some n => if n.isEmpty then fallback else n
            | none => fallback
          | none => fallback
    | 67 => s.named r.z addr
    | 29 => s!"({go r.x} | {go r.y})"
    | 51 => s!"(elim [{", ".intercalate (list r.x)}] [{", ".intercalate (list r.y)}] {go r.z})"
    | 79 =>
      match s.dump.index[r.y]? with
      | some lk => s!"(elim {go r.x} [{go lk.x}, {go lk.y}] {go r.z})"
      | none => s!"(elim {go r.x} ?{r.y} {go r.z})"
    | 71 =>
      match s.dump.index[r.y]? with
      | some lk => s!"(elim {go r.x} [{go lk.x}, {go lk.y}] {go r.z})"
      | none => s!"(elim {go r.x} ?{r.y} {go r.z})"
    | 64 =>
      if r.y = 0 then s!"(| {s.key r.x} -> {go r.z})"
      else s!"(| {s.key r.x} [{s.dim r.y}] -> {go r.z})"
    | 65 => s!"({go r.x} ({s.dim r.z}))"
    | 68 => s!"({go r.x} * {go r.y} + {go r.z})"
    | 69 => s!"({go r.x} * {go r.y})"
    | 70 => s!"({go r.x} <= {go r.y})"
    | 72 => s!"(by counting : {go r.x})"
    | 73 => s!"({go r.x} + {go r.y})"
    | 74 => s!"({go r.x} * {go r.y})"
    | 75 => s!"(absurd {go r.x} {go r.y})"
    | 76 =>
      let face := if r.y = 0 then "" else s!" [{s.dim r.y}]"
      s!"(transport {go r.x}{face} {go r.z})"
    | 77 => s!"(comp {go r.x} [{s.sides r.y fuel}] {go r.z})"
    | tag => s!"⟨{tag}@{addr}⟩"

partial def Shown.sides (s : Shown) (tube : Nat) (fuel : Nat) : String :=
  match s.dump.index[tube]? with
  | some t =>
    let rec walk (a : Nat) (n : Nat) : List String :=
      if a < 3 || n = 0 then [] else
      match s.dump.index[a]? with
      | some r => s!"{s.dim r.x} -> | {s.key t.x} -> {s.term r.y (fuel - 1)}" :: walk r.z (n - 1)
      | none => []
    ", ".intercalate (walk t.z 64)
  | none => s!"?{tube}"

partial def Shown.level (s : Shown) (addr : Nat) : String :=
  match s.dump.index[addr]? with
  | some r =>
    match r.tag with
    | 15 =>
      let off := s.nat r.y
      if r.x = 0 then toString off
      else if off = 0 then s.key r.x
      else s!"({s.key r.x} + {off})"
    | 16 => s!"(max {s.level r.x} {s.level r.y})"
    | _ => s!"?{addr}"
  | none => s!"?{addr}"

end

end Recheck
