import Median.TapeIO
import Median.Boolean

-- Tiny exhaustive test oracle. The guard prevents accidental exponential runs.
open Median Median.Circuit Median.Oracle Median.Fixed Median.Wire Median.Executable

def tiny (xs : Word) : Bool :=
  match parse xs with
  | none => false
  | some q =>
    if q.a + q.b + q.c > 12 || write q != xs then false else
    (List.range (2^q.a)).any fun i =>
    (List.range (2^q.b)).all fun j =>
    (List.range (2^q.c)).any fun k =>
      Fixed.run q (fun u => i.testBit u.val) (fun u => j.testBit u.val) (fun u => k.testBit u.val)

def sample : Coins 0 0 := (fun i => if i.val = 0 then 1 else 0,fun _ => 0)

def main : IO Unit := do
  let q := TapeIO.channel tiny
  let f : Median.Boolean.Formula 0 1 1 := .con (.dis (.inv (.y 0)) (.z 0)) (.dis (.inv (.z 0)) (.y 0))
  let bits := Median.Boolean.reduce f
  unless q bits && !q (bits ++ [false]) && !q bits.dropLast do
    throw (IO.userError "quantified matrix or delimiter")
  for b in [false,true] do
    match Executable.random 0 0 q [b] [sample,sample] with
    | some (some (some c),z) =>
      unless valid 0 0 c && table 0 0 c 0 == b && z == (if b then 14 else 7) do
        throw (IO.userError "incorrect witness or query count")
    | _ => throw (IO.userError "witness missing")
  unless (Executable.random 0 0 q [] [sample]).isNone &&
      (Executable.random 0 0 q [true,false] [sample]).isNone do
    throw (IO.userError "length validation")
  -- A nonconstant input projection and an in-regime one-gate feasibility check.
  let r : Coins 1 0 := (fun i => if i.val = 1 then 1 else 0,fun i => if i.val = 0 then 1 else 0)
  match Executable.random 1 0 q [false,true] [r] with
  | some (some (some c),z) =>
    unless valid 1 0 c && out 1 0 c == 2 && z == 11 do
      throw (IO.userError "input projection or query count")
  | _ => throw (IO.userError "nonconstant witness missing")
  unless feasible 1 1 q none do
    throw (IO.userError "one-gate language")
  unless (deterministic 1 1 (fun _ => false) [true,false]).isSome do
    throw (IO.userError "early drain")
  IO.println "Lean execution passed (quantifiers, damaged frames, channel, seeds, EOF and early drain)."
