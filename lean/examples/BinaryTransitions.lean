import FixedPoint
import Machine
import Legacy
open FixedPoint FixedPoint.Binary FixedPoint.Online

namespace BinaryCheck

def sees (t : Tape) (w : Word) : Bool :=
  (t (-1)).isNone && (t w.length).isNone &&
    (List.range w.length).all fun i => t i == w[i]?

def matchesStore (t : Tapes) (s : Store) :=
  sees t.a s.a && sees t.b s.b && sees t.c s.c && sees t.d s.d

def packet : Request := ⟨.map,[2,1/4]⟩
def answer : List ℚ := [3/4]
def x : Input := ⟨1,1,1/2,true⟩
def savedState : Online.State := ⟨[],⟨[],[]⟩⟩
def restored : Online.State := ⟨[],⟨[],answer⟩⟩

def execute (M : Machine) (target : Store) :
    ℕ → Option M.Q → Tapes → ℕ → ℕ → Option (ℕ × ℕ)
  | 0,_,_,_,_ => none
  | _+1,none,t,n,b =>
    if matchesStore t target then some (n,b) else none
  | a+1,some p,t,n,b =>
    match M.step p (read t) with
    | (.move w,j) => execute M target a j (moveAll w t) (n+1) b
    | (.wire,j) =>
      if b == 0 && sees t.b (code packet) then
        execute M target a j {t with b := showTape (code answer)} n (b+1)
      else none

def check (name : String) (src : Event) (target : Store) (expected ports : ℕ) : IO Unit := do
  let M := compile react
  let result := execute M target (expected+ports+1) (some M.start) (image (eventTape x src)) 0 0
  unless result == some (expected,ports) do
    throw (IO.userError s!"{name} failed with {result}")
  IO.println s!"{name} passed with {expected} local transitions and {ports} exchanges"

#eval check "next" (.next savedState) (liveTape x savedState) 12 0
#eval check "result" (.result answer) (finalTape answer) 5 0
#eval check "map" (.ask packet savedState) (liveTape x restored)
  (9*mass packet + 6*mass answer + 25) 1
end BinaryCheck
