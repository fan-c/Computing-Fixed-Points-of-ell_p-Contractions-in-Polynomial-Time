import Machine.FnCellBounds

noncomputable section
namespace FixedPoint.Online.Proof.Rational
open Bits Cells Selection RatGame
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {b : Tariff.Size} {D : Band b} {x y r₀ : ℝ}

open Design
variable {J : Type} [Fintype J] [Nonempty J] {X : Data J} {B : Band (Tariff.Finite.capacity X)}
local instance (s : String) : Decidable (Init.legalName s) := by unfold Init.legalName;infer_instance
local instance (d s : String) : Decidable (Init.other d s) := by unfold Init.other;infer_instance

open Slices
variable {u₀ : Profile} {st : FixedPoint.State J} {d : J}

variable {t : (Design.scale X).Mark} {q : ℕ}

variable {m₀ : u₀.Models st d}

theorem markInject (X : Data J) {t k : (Design.scale X).Mark}
    (e : (Design.scale X).markNumber t = (Design.scale X).markNumber k) : t=k :=
  (Design.scale X).markInjective (Fin.ext e)

set_option maxHeartbeats 1100000 in
theorem nextStep (h : Budget p X B) (g : Measured X u₀ (B.W 0))
    (rdy : LabelsReady (Design.scale X) m₀ j a) (hi : i < marks X)
    (c : Candidate X m₀ t a i v) (fit : bitsOK p.W (num v "endCell")) :
    ∃ y, Runs p scanEnd (v.set "z" i) y ∧ Candidate X m₀ t a (i+1) y ∧
      bitsOK p.W (num y "endCell") := by
  let s := Design.scale X
  obtain ⟨k,idx⟩ := markAt X hi
  let x := cell a "2/mark" j i
  let z := v.set "z" i
  have mark : (x:ℝ) = s.mark m₀ k := by unfold x;rw [← idx];exact rdy.values k
  have val' : val z.mem (Finite.mark (r "j") (r "z")) = x := by
    change cell z "2/mark" ⌊num v "j"⌋₊ ⌊(i:ℚ)⌋₊ = _
    rw [c.same.num _ (by decide),rdy.axis,Nat.floor_natCast,Nat.floor_natCast]
    simp [z,x,afterSet,c.same.cell "2/mark" (by decide)]
  have test : val z.mem compareMark = 1 ↔ s.mark m₀ t < s.mark m₀ k := by
    change (if num v "startCell" < val z.mem (Finite.mark (r "j") (r "z")) then
      (1:ℚ) else 0) = 1 ↔ _
    rw [val',← mark,← c.first,Rat.cast_lt];simp
  have fr : Same a z nextKeys := c.same.set (by decide) _
  by_cases lt : s.mark m₀ t < s.mark m₀ k
  · let q := min (num v "endCell") x
    have e : (q:ℝ) = min (num v "endCell":ℝ) (s.mark m₀ k) := by
      unfold q;rw [Rat.cast_min,mark]
    have ok : bitsOK p.W q := by
      rcases le_total (num v "endCell") x with u|u
      · rw [show q=num v "endCell" from min_eq_left u];exact fit
      · rw [show q=x from min_eq_right u];exact store (h.cap (by decide)) (markWidth g m₀ k) mark
    have run : Runs p replaceEnd z (z.set "endCell" q) := by
      apply Runs.set _ ok
      change min (num v "endCell") (val z.mem (Finite.mark (r "j") (r "z"))) = _
      rw [val']
    refine ⟨_,Walk.ifYes (test.mpr lt) run,
      ⟨fr.set (by decide) _,c.first,?_,?_,?_⟩,ok⟩
    · change _ ≤ (q:ℝ)
      rw [e];exact le_min c.low ((s.successor m₀ t).2.2 k lt)
    · change (q:ℝ) ≤ _
      rw [e];exact (min_le_left _ _).trans c.last
    intro l hl ll
    change (q:ℝ) ≤ _
    rw [e]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl|hl
    · exact (min_le_left _ _).trans (c.above l hl ll)
    · have id := markInject X (hl.trans idx.symm)
      rw [id];exact min_le_right _ _
  refine ⟨z,Walk.ifNo (test.not.mpr lt),⟨fr,c.first,c.low,c.last,?_⟩,fit⟩
  intro l hl ll
  rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl|hl
  · exact c.above l hl ll
  · have id := markInject X (hl.trans idx.symm)
    exact False.elim (lt (id ▸ ll))

def searchCmd := [set "startCell" (Finite.mark (r "j") (r "c")),set "endCell" 1,
  times "z" (r "marks") scanEnd]

theorem successorRun (h : Budget p X B) (g : Measured X u₀ (B.W 0))
    (rdy : LabelsReady (Design.scale X) m₀ j a) (pos : num a "c" = (Design.scale X).markNumber t) :
    ∃ v, Front p searchCmd a v ∧ Same a v nextKeys ∧
      (num v "startCell":ℝ) = (Design.scale X).mark m₀ t ∧
      (num v "endCell":ℝ) = (Design.scale X).next m₀ t := by
  let s := Design.scale X
  let x := cell a "2/mark" j (s.markNumber t)
  let v := (a.set "startCell" x).set "endCell" 1
  have read : val a.mem (Finite.mark (r "j") (r "c")) = x := by
    change cell a "2/mark" ⌊num a "j"⌋₊ ⌊num a "c"⌋₊ = _
    rw [rdy.axis,pos,Nat.floor_natCast,Nat.floor_natCast]
  let Q (i : ℕ) (v : Point S) := Candidate X m₀ t a i v ∧ bitsOK p.W (num v "endCell")
  have init : Q 0 v := by
    have cast : (num v "endCell":ℝ) = 1 := Rat.cast_one
    exact ⟨⟨((Same.refl _).set (s:="startCell") (by decide) _).set (by decide) _,
      rdy.values t,cast.symm ▸ (s.successor m₀ t).2.1,cast.le,by simp⟩,fit_one _⟩
  have len : ⌊val v.mem (r "marks")⌋₊ = marks X := by
    change ⌊num a "marks"⌋₊ = _
    rw [rdy.len,Nat.floor_natCast];rfl
  obtain ⟨y,run,c,_⟩ := iterate (p:=p) (s:="z") (R:=Q) len
    ((Tariff.Finite.fits X).marks.trans h.fuel) init
    (fun _ hi _ f => nextStep h g rdy hi f.1 f.2)
  have ok := store (h.cap (by decide)) (markWidth g m₀ t) (rdy.values t)
  exact ⟨y,.cons (.set read ok) (.cons (.set rfl (fit_one _)) (.cons run .nil)),c.same,c.first,
    le_antisymm (boundNext X m₀ t c.last (fun k => c.above k (markPos k))) c.low⟩

end FixedPoint.Online.Proof.Rational
