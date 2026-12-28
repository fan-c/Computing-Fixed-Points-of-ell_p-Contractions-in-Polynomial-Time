import Machine.FnPower

noncomputable section
namespace FixedPoint.Online.Proof.Rational
open Bits Cells Selection RatGame
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {b : Tariff.Size} {D : Band b} 

open Init
structure LogAt (a : Point S) (d : String) (q x : ℚ) (i : ℕ) (u : Point S) : Prop where
  base : num u "logBase" = q
  target : num u "logGoal" = x
  power : num u "curPow" = q^i
  count : num u d = i
  same : ∀ s, other d s → num u s = num a s

variable {d : String} {q x : ℚ}

theorem logStep {u : Point S} (name : legalName d) (small : i+1 ≤ p.W) (ok : bitsOK p.W (q^(i+1)))
    (e : LogAt a d q x i u) :
    ∃ b, Runs p (bodyLog d) (u.set "logStep" i) b ∧ LogAt a d q x (i+1) b := by
  let v := (u.set "logStep" i).set "curPow" (q^(i+1))
  have mul : val (u.set "logStep" i).mem (r "curPow" * r "logBase") =
      q^(i+1) := by
    change num u "curPow" * num u "logBase" = _
    rw [e.power,e.base,pow_succ]
  have plus : val v.mem (r d + 1) = ((i+1:ℕ):ℚ) := by
    change num v d + 1 = _
    rw [show num v d = i by simp [v,read_set,name.2.2.2.1,name.2.2.1,e.count],Nat.cast_succ]
  refine ⟨v.set d (i+1:ℕ),.cons (.set mul ok)
    (.cons (.set plus (fit_nat (p:=p) small)) .skip),?_⟩
  rcases name with ⟨l,r,s,t,_⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp [v,read_set,Ne.symm l,e.base]
  · simp [v,read_set,Ne.symm r,e.target]
  · simp [v,read_set,Ne.symm t]
  · simp [read_set]
  intro j k
  simp [v,read_set,k.1,k.2.2.2.1,k.2.2.2.2,e.same j k]

theorem logLoop (name : legalName d) (room : m ≤ p.W) (bound : ∀ i : ℕ, m ≤ i ↔ x ≤ q^i)
    (ok : ∀ i, i ≤ m → bitsOK p.W (q^i)) (fuel i : ℕ)
    (low : i ≤ m) (high : m ≤ i+fuel) (u : Point S) (h : LogAt a d q x i u) :
    ∃ b, (∀ t, Path p (.iter "logStep" i fuel testLog (bodyLog d)::t) u t b) ∧
      LogAt a d q x (m) b := by
  induction fuel generalizing i u with
  | zero =>
    have e : m = i := by omega
    rw [e]
    exact ⟨u,fun _ => .internal rfl rfl rfl .refl,h⟩
  | succ fuel ih =>
    have test : val (push u.mem ⟨"logStep",0,0,0⟩ i) testLog =
        if q^i < x then 1 else 0 := by
      change (if num u "curPow" < num u "logGoal" then (1:ℚ) else 0) = _
      rw [h.power,h.target]
    by_cases e : i < m
    · have less : q^i < x := lt_of_not_ge (fun g => e.not_ge ((bound i).mpr g))
      rw [if_pos less] at test
      obtain ⟨b,r,z⟩ := logStep (p:=p) name (e.trans_le room) (ok _ e) h
      obtain ⟨v,path,ok⟩ := ih (i+1) e (by omega) b z
      exact ⟨v,fun t => .internal (b:=u.set "logStep" i)
        (by simp [Point.cursor,step,dispatch,test,Point.set,Point.write]) rfl rfl
        ((r _).join (path t)),ok⟩
    · have stop : x ≤ q^i := (bound i).mp (by omega)
      rw [if_neg (not_lt.mpr stop)] at test
      rw [show m = i by omega]
      exact ⟨u,fun _ => .internal (by simp [Point.cursor,step,dispatch,test]) rfl rfl .refl,h⟩


theorem computeLog {base term : E} (bq : val a.mem base = q) (name : legalName d) (read : val (a.set "logBase" q).mem term = x)
    (lim : num a "limit" = p.K) (small : bitsOK p.W x) (w : bitsOK p.W q)
    (bound : ∀ i : ℕ, m ≤ i ↔ x ≤ q^i) (ok : ∀ i, i ≤ m → bitsOK p.W (q^i))
    (count : m ≤ p.K) (room : m ≤ p.W) :
    ∃ b, Runs p (logInto d base term) a b ∧ LogAt a d q x (m) b := by
  let u := ((((a.set "logBase" q).set "logGoal" x).set "curPow" 1).set d 0)
  have l : ⌊val u.mem (r "limit")⌋₊ = p.K := by
    simp [u,reg,read_set,Ne.symm name.2.2.2.2,lim]
  have init : LogAt a d q x 0 u := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · simp [u,read_set,Ne.symm name.1]
    · simp [u,read_set,Ne.symm name.2.1]
    · simp [u,read_set,Ne.symm name.2.2.2.1]
    · simp [u,read_set]
    intro j k
    simp [u,read_set,k.1,k.2.1,k.2.2.1,k.2.2.2.2]
  obtain ⟨b,path,z⟩ := logLoop (p:=p) name room bound ok p.K 0 (Nat.zero_le _) (by simpa) u init
  have r : Runs p (.loop "logStep" (Online.r "limit") testLog (bodyLog d)) u b := by
    intro t
    exact .internal (by simp [Point.cursor,step,dispatch,l]) rfl rfl (path t)
  have test : val b.mem (le (Online.r "logGoal") (Online.r "curPow")) = 1 := by
    change (if num b "logGoal" ≤ num b "curPow" then (1:ℚ) else 0) = _
    rw [z.power,z.target,if_pos ((bound m).mp le_rfl)]
  exact ⟨b,.cons (.set bq w) (.cons (.set read small)
    (.cons (.set rfl (fit_one _)) (.cons (.set rfl (fit_zero _))
    (.cons r (.cons (.guard test) .skip))))),z⟩


end FixedPoint.Online.Proof.Rational
