import Machine.FnFinish

noncomputable section
namespace FixedPoint.Online.Proof.Rational
open Bits Cells Selection RatGame
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {b : Tariff.Size} {D : Band b} {x y r₀ : ℝ}

def scaleBlock := block [set "taken" 0,.loop "scale" (r "M") test tick,finish]

theorem fractional {l : ℕ} (src : Prepared a r₀ m) (fw : Short (D.W l) r₀)
    (xw : Short (D.W l) x) (len : m+7 ≤ b.H) (cnt : n ≤ b.H)
    (room : D.W (l+6) ≤ p.W) (fuel : b.H ≤ p.K)
    (fr : Same a v powerKeys) (unit : (num v "unit":ℝ) = x) (value : (num v "pw":ℝ) = x^n) :
    ∃ y, Runs p scaleBlock v y ∧ Same a y powerKeys ∧
      (num y "pw":ℝ) = x^n * fraction r₀ m m x := by
  let z := v.set "taken" 0
  have st : Step a z r₀ x m n 0 m := by
    refine ⟨fr.set (by decide) _,by simp [z,Init.read_set],?_,?_,?_⟩ <;>
      simp [z,Init.read_set,unit,value]
  obtain ⟨u,j,t,path,h,g,l⟩ := scaleRun src fw xw len cnt
    ((D.mono (by omega)).trans room) m (by simp) st
  have A : Runs p (.loop "scale" (r "M") test tick) z u := by
    have count : ⌊val z.mem (r "M")⌋₊ = m := by
      rw [reg,st.same.num _ (by decide),src.degree,Nat.floor_natCast]
    have sm := (by omega : m ≤ b.H).trans fuel
    exact fun t => .internal (by simp [Point.cursor,step,dispatch,count,sm]) rfl rfl (path t)
  obtain ⟨y,run,e⟩ := finishPower src fw xw len cnt room h g l fuel
  exact ⟨y,.cons (.set rfl (fit_zero _)) (A.cons (run.cons .skip)),e⟩

theorem powerRun {l : ℕ} {expr : E}
    (src : Prepared a (r₀-⌊r₀⌋₊) m) (integer : num a "integer" = ⌊r₀⌋₊)
    (nonneg : 0 ≤ r₀) (base : (val a.mem expr:ℝ) = x)
    (fw : Short (D.W l) (r₀-⌊r₀⌋₊)) (xw : Short (D.W l) x)
    (len : m+7 ≤ b.H) (cnt : ⌊r₀⌋₊ ≤ b.H)
    (room : D.W (l+6) ≤ p.W) (fuel : b.H ≤ p.K) :
    ∃ y, Runs p (Finite.power expr) a y ∧ Same a y powerKeys ∧
      (num y "pw":ℝ) = RatGame.pw r₀ m x := by
  let v := a.set "unit" (val a.mem expr)
  have ok : bitsOK p.W (val a.mem expr) := by
    apply fits _ ((D.mono (show l ≤ l+6 by omega)).trans room)
    rw [base];exact xw
  have h : Runs p (set "unit" expr) a v := .set rfl ok
  obtain ⟨u,run,fr,pw⟩ := intoRun (d:="pw") (z:=r "unit") (e:=r "integer") (a:=v)
    (by decide) base (show val (v.set "powerBase" (val v.mem (r "unit"))).mem
      (r "integer") = (⌊r₀⌋₊:ℚ) from integer) xw cnt fuel ((D.mono (by omega)).trans room)
  have same : Same a u powerKeys :=
    ((Same.refl _).set (s:="unit") (by decide) _).trans (fr.more (by decide))
  have sign : val u.mem (lt 0 (r "frac")) = 1 ↔ r₀ ≠ ⌊r₀⌋₊ := by
    have e : 0 < num u "frac" ↔ r₀ ≠ ⌊r₀⌋₊ := by
      rw [← Rat.cast_lt (K:=ℝ),Rat.cast_zero,same.num _ (by decide),src.frac]
      have := Nat.floor_le nonneg
      constructor
      · exact fun h e => by rw [← e,sub_self] at h;exact lt_irrefl _ h
      · intro ne;exact sub_pos.mpr (lt_of_le_of_ne this (Ne.symm ne))
    change (if 0 < num u "frac" then (1:ℚ) else 0) = 1 ↔ _
    rw [← e];simp
  by_cases tie : r₀ = ⌊r₀⌋₊
  · have skip : Runs p (onlyIf (lt 0 (r "frac")) scaleBlock) u u :=
      Walk.ifNo (sign.not.mpr (not_not.mpr tie))
    refine ⟨u,h.cons (run.cons (skip.cons .skip)),same,?_⟩
    simpa only [RatGame.pw,if_pos tie] using pw
  have unit : (num u "unit":ℝ) = x := by rw [fr.num _ (by decide)];exact base
  obtain ⟨y,g,f,z⟩ := fractional src fw xw len cnt room fuel same unit pw
  refine ⟨y,h.cons (run.cons ((Walk.ifYes (sign.mpr tie) g).cons .skip)),f,?_⟩
  simpa only [RatGame.pw,if_neg tie] using z

end FixedPoint.Online.Proof.Rational
