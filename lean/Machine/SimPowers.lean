import Machine.SimLog

namespace FixedPoint.Online.Proof.Init
open Cells Check
variable {S : Type} {p : Env S} {a : Point S} {n i : ℕ} {d : String} {x : ℚ}

theorem computeLog {term : E} (name : legalName d) (read : val a.mem term = x)
    (indep : val (a.set "logBase" 2).mem term = val a.mem term)
    (lim : num a "limit" = p.K) (small : bitsOK p.W x) (h : 1 ≤ p.W)
    (count : lg x ≤ p.K) (room : lg x ≤ p.W) :
    ∃ b, Runs p (dl d term) a b ∧ LogAt a d x (lg x) b := by
  let u := ((((a.set "logBase" 2).set "logGoal" x).set "curPow" 1).set d 0)
  have l : ⌊val u.mem (r "limit")⌋₊ = p.K := by
    simp [u,reg,read_set,Ne.symm name.2.2.2.2,lim]
  have init : LogAt a d x 0 u := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · simp [u,read_set,Ne.symm name.1]
    · simp [u,read_set,Ne.symm name.2.1]
    · simp [u,read_set,Ne.symm name.2.2.2.1]
    · simp [u,read_set]
    intro j k
    simp [u,read_set,k.1,k.2.1,k.2.2.1,k.2.2.2.2]
  obtain ⟨b,path,z⟩ := logLoop (p:=p) name room p.K 0 (Nat.zero_le _) (by simpa) u init
  have r : Runs p (.loop "logStep" (Online.r "limit") testLog (bodyLog d)) u b := by
    intro t
    exact .internal (by simp [Point.cursor,step,dispatch,l]) rfl rfl (path t)
  have test : val b.mem (le (Online.r "logGoal") (Online.r "curPow")) = 1 := by
    change (if num b "logGoal" ≤ num b "curPow" then (1:ℚ) else 0) = _
    rw [z.power,z.target,if_pos ((lg_iff _).mp le_rfl)]
  have w : bitsOK p.W 2 := by simpa using twoPow (p:=p) h
  exact ⟨b,.cons (.set rfl w) (.cons (.set (indep.trans read) small)
    (.cons (.set rfl (fit_one _)) (.cons (.set rfl (fit_zero _))
    (.cons r (.cons (.guard test) .skip))))),z⟩

def clear (s : String) :=
  s ≠ "decay" ∧ s ≠ "powerStep" ∧ s ≠ "powerBase" ∧ s ≠ "powerExp"

structure PowerAt (a : Point S) (x : ℚ) (i : ℕ) (u : Point S) : Prop where
  base : num u "powerBase" = x
  power : num u "decay" = x^i
  same : ∀ s, clear s → num u s = num a s

theorem computePower (base : num a "factor" = x) (exp : num a "steps" = n)
    (fit : bitsOK p.W x) (len : n ≤ p.K) (space : n ≤ p.W)
    (powers : ∀ i, i ≤ n → bitsOK p.W (x^i)) :
    ∃ b, Runs p (powInto "decay" (r "factor") (r "steps")) a b ∧ PowerAt a x n b := by
  let u := ((a.set "powerBase" x).set "powerExp" n).set "decay" 1
  have init : PowerAt a x 0 u := by
    refine ⟨rfl,by simp [u,read_set],?_⟩
    intro s k
    simp [u,read_set,k.1,k.2.2.1,k.2.2.2]
  have count : ⌊val u.mem (r "powerExp")⌋₊ = n := Nat.floor_natCast n
  let c := set "decay" (r "decay" * r "powerBase")
  have tick (i : ℕ) (hi : i < n) (v : Point S) (z : PowerAt a x i v) :
      ∃ b, Runs p c (v.set "powerStep" i) b ∧ PowerAt a x (i+1) b := by
    have op : val (v.set "powerStep" i).mem (r "decay"*r "powerBase") = x^(i+1) := by
      change num v "decay"*num v "powerBase" = _
      rw [z.power,z.base,pow_succ]
    refine ⟨_,.set op (powers _ hi),z.base,rfl,?_⟩
    intro s k
    simp [read_set,k.1,k.2.1,z.same s k]
  obtain ⟨b,go,z⟩ := iterate (R:=PowerAt a x) count len init tick
  have e : val (a.set "powerBase" x).mem (r "steps") = n := exp
  exact ⟨b,.cons (.set (show val a.mem (r "factor") = x from base) fit)
    (.cons (.set e (fit_nat (p:=p) space))
      (.cons (.set rfl (fit_one _)) (.cons go .skip))),z⟩

end FixedPoint.Online.Proof.Init
