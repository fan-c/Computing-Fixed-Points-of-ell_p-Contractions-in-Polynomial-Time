import FixedPoint.RationalRows

noncomputable section
open Finset Real
namespace FixedPoint.RatGame

open One.Paper View

theorem conditional {A H : Type} [Fintype A] [Fintype H] [DecidableEq H]
    (μ : Law A) (q : ∀ i, μ.w i ∈ Q) (label : A → H) (h : H) (i : A) :
    (μ.given label h).w i ∈ Q := by
  have d (j : A) : μ.part label h j ∈ Q := by
    unfold Law.part;split;exact q j;exact Q.zero_mem
  unfold Law.given
  split
  · exact Q.div_mem (d i) (Q.sum_mem fun j _ => d j)
  · exact q i

variable {J : Type} [Fintype J] [Nonempty J] [DecidableEq J] {P : Data J}
  {s : Scale (P.p-1) P.z} {b : State J} {w : View b} {O : Engine}

omit [Nonempty J] in
theorem again (h : Arithmetic s w) (z : w.Played s) (law : ∀ i, z.μ.w i ∈ Q)
    (rows : ∀ i, good s w (z.ms i)) (j : J) : Exact ((w.select s z).push j) := by
  apply h.update
  · intro i
    let label := fun k : z.μ.Support => (z.ms k.val).label
    exact conditional z.μ.onSupport (fun u => law u.val) label (w.select s z).label i.val
  · intro i u e
    exact rows i.val.val u e

theorem closed (a : RationalData P) (o : O.rational) (small : Budget s) (enough : Enough s)
    {n : ℕ} (hn : n ≤ P.rounds) (d : Bank s n) (h : Arithmetic s d.view) :
    hit (Drive.loop s small enough O n hn d).val := by
  induction n with
  | zero => exact d.impossible.elim
  | succ n ih =>
    have r := h.play a o enough
    rw [Drive.loop]
    generalize (d.view.play s enough O).val = u at r ⊢
    cases u with
    | inl x => exact r
    | inr z =>
      exact ih (by omega) (d.advance hn small (d.view.select s z))
        ⟨a.p,a.ε,h.width,again h z r.1 r.2⟩

theorem rational_output (a : RationalData P) (o : O.rational) :
    ∀ j, (Design.run P O).val.val j ∈ Q := by
  have g : (Design.scale P).ρ ∈ Q := by
    change 1/(Design.R P:ℝ) ∈ Q
    rational_data
  exact closed a o (Design.budget P) (Design.enough P) le_rfl
    (Bank.start (Design.scale P)) ⟨a.p,a.ε,g,fun _ => Exact.initial⟩

theorem certified (a : RationalData P) (o : O.rational) :
    let z := Design.run P O
    let tr := Drive.sizes z.log
    InCube z.val.val ∧ (∀ j, z.val.val j ∈ Q) ∧ dp P.p (P.F₀ z.val.val) z.val.val ≤ P.ε ∧
    (tr.queries:ℝ) ≤ P.bound 742 ∧ (tr.programs:ℝ) ≤ P.bound 744 ∧
    tr.fits (Drive.cols (Design.scale P)) (Drive.rows (Design.scale P)) ∧
    (Drive.cols (Design.scale P):ℝ) ≤ P.bound 368 ∧
    (Drive.rows (Design.scale P):ℝ) ≤ P.bound 369 := by
  obtain ⟨u,v⟩ := Design.headline P O
  exact ⟨u,rational_output a o,v⟩

end FixedPoint.RatGame
