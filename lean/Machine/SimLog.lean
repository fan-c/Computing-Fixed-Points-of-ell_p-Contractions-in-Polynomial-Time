import Machine.SimCost

namespace FixedPoint.Online.Proof.Init
open Cells Check
variable {S : Type} {p : Env S} {a : Point S} {n i : ℕ} {d : String} {x : ℚ}

theorem read_set (a : Point S) (s d : String) (q : ℚ) :
    num (a.set d q) s = if s = d then q else num a s := by
  simp [num,afterSet]

theorem twoPow (h : i ≤ p.W) : bitsOK p.W ((2:ℚ)^i) := by
  apply fits (n:=i) _ h
  rw [Rat.cast_pow,Rat.cast_ofNat]
  have z := Bits.small (n:=i) (i:=2^i) le_rfl
  push_cast at z;exact z

def legalName (d : String) := d ≠ "logBase" ∧ d ≠ "logGoal" ∧ d ≠ "logStep" ∧
  d ≠ "curPow" ∧ d ≠ "limit"

def other (d s : String) :=
  s ≠ d ∧ s ≠ "logBase" ∧ s ≠ "logGoal" ∧ s ≠ "logStep" ∧ s ≠ "curPow"

def testLog := lt (r "curPow") (r "logGoal")
def bodyLog (d : String) := block [
  set "curPow" ((r "curPow")*(r "logBase")), inc d 1]

structure LogAt (a : Point S) (d : String) (x : ℚ) (i : ℕ) (u : Point S) : Prop where
  base : num u "logBase" = 2
  target : num u "logGoal" = x
  power : num u "curPow" = 2^i
  count : num u d = i
  same : ∀ s, other d s → num u s = num a s

theorem logStep {u : Point S} (name : legalName d) (small : i+1 ≤ p.W)
    (e : LogAt a d x i u) :
    ∃ b, Runs p (bodyLog d) (u.set "logStep" i) b ∧ LogAt a d x (i+1) b := by
  let v := (u.set "logStep" i).set "curPow" (2^(i+1))
  have mul : val (u.set "logStep" i).mem (r "curPow" * r "logBase") =
      (2:ℚ)^(i+1) := by
    change num u "curPow" * num u "logBase" = _
    rw [e.power,e.base,pow_succ]
  have plus : val v.mem (r d + 1) = ((i+1:ℕ):ℚ) := by
    change num v d + 1 = _
    rw [show num v d = i by simp [v,read_set,name.2.2.2.1,name.2.2.1,e.count],Nat.cast_succ]
  refine ⟨v.set d (i+1:ℕ),.cons (.set mul (twoPow (p:=p) small))
    (.cons (.set plus (fit_nat (p:=p) small)) .skip),?_⟩
  rcases name with ⟨l,r,s,t,_⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp [v,read_set,Ne.symm l,e.base]
  · simp [v,read_set,Ne.symm r,e.target]
  · simp [v,read_set,Ne.symm t]
  · simp [read_set]
  intro j k
  simp [v,read_set,k.1,k.2.2.2.1,k.2.2.2.2,e.same j k]

theorem logLoop (name : legalName d) (room : lg x ≤ p.W) (fuel i : ℕ)
    (low : i ≤ lg x) (high : lg x ≤ i+fuel) (u : Point S) (h : LogAt a d x i u) :
    ∃ b, (∀ t, Path p (.iter "logStep" i fuel testLog (bodyLog d)::t) u t b) ∧
      LogAt a d x (lg x) b := by
  induction fuel generalizing i u with
  | zero =>
    have e : lg x = i := by omega
    rw [e]
    exact ⟨u,fun _ => .internal rfl rfl rfl .refl,h⟩
  | succ fuel ih =>
    have test : val (push u.mem ⟨"logStep",0,0,0⟩ i) testLog =
        if (2:ℚ)^i < x then 1 else 0 := by
      change (if num u "curPow" < num u "logGoal" then (1:ℚ) else 0) = _
      rw [h.power,h.target]
    by_cases e : i < lg x
    · have less : (2:ℚ)^i < x := lt_of_not_ge (fun g => e.not_ge ((lg_iff _).mpr g))
      rw [if_pos less] at test
      obtain ⟨b,r,z⟩ := logStep (p:=p) name (e.trans_le room) h
      obtain ⟨v,path,ok⟩ := ih (i+1) e (by omega) b z
      exact ⟨v,fun t => .internal (b:=u.set "logStep" i)
        (by simp [Point.cursor,step,dispatch,test,Point.set,Point.write]) rfl rfl
        ((r _).join (path t)),ok⟩
    · have stop : x ≤ (2:ℚ)^i := (lg_iff _).mp (by omega)
      rw [if_neg (not_lt.mpr stop)] at test
      rw [show lg x = i by omega]
      exact ⟨u,fun _ => .internal (by simp [Point.cursor,step,dispatch,test]) rfl rfl .refl,h⟩

end FixedPoint.Online.Proof.Init
