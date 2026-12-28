import FixedPoint.Solve
import FixedPoint.CallBounds

/-! A run with the standard initial radius and tolerance in each EAH call.
The inner and outer lists can be padded to Nf and Nc in every round. -/
noncomputable section
namespace FixedPoint
open EAH
namespace EAH

theorem standard_kit (I : Type) [Fintype I] [Nonempty I] {ζ : ℝ}
    (hζ : 0 < ζ) (hz : ζ ≤ 1) :
    ∃ K : Kit I ζ, K.N = calls (Fintype.card I) ζ := by
  obtain ⟨S,⟨C⟩⟩ := geometry hζ I
  have hd : 1 ≤ (Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos
  have hd' : 0 < (Fintype.card I:ℝ) := by linarith
  refine ⟨⟨S,tolerance (Fintype.card I) ζ,radius (Fintype.card I),?_,?_,
    (radius_exact _).symm.le,?_,(gap_exact Fintype.card_pos ζ).le,C,
    fun P h b => exact_lp I P h b _ (Nat.zero_lt_succ _)⟩,rfl⟩
  · unfold tolerance;positivity
  · rw [tolerance,div_le_iff₀ (by positivity)];linarith
  · unfold radius;positivity

end EAH
variable {J : Type} [Fintype J] [Nonempty J] [DecidableEq J]
  {P : Problem J} {b : State J}

structure Stage (P : Problem J) (b : State J) where
  r : Prepared P b
  coarse : r.nc = P.nc
  fine : r.ne = P.ne
  windows : r.exactWindows
  K : Kit (FineKeys J r.grid.S) P.ζ
  L : Kit (CoarseKeys J (Fin r.nc) r.grid.S) P.ζ
  inner : K.N = P.Nf
  outer : L.N = P.Nc

namespace Stage

theorem build (P : Problem J) (b : State J) : Nonempty (Stage P b) := by
  obtain ⟨d,hc,he,hw⟩ := exact_layout P b
  let r := d.prepare
  have c : r.nc = P.nc := hc
  letI : Nonempty (Fin r.nc) := ⟨⟨0,c.symm ▸ P.nc_pos⟩⟩
  obtain ⟨K,f⟩ := standard_kit (FineKeys J r.grid.S) P.zeta_pos P.zeta_lt_one.le
  obtain ⟨L,g⟩ := standard_kit (CoarseKeys J (Fin r.nc) r.grid.S) P.zeta_pos P.zeta_lt_one.le
  refine ⟨⟨r,c,he,hw,K,L,f.trans ?_,g.trans ?_⟩⟩
  · rw [fine_dimension];rfl
  · rw [coarse_dimension,Fintype.card_fin,c];rfl

variable (s : Stage P b)
inductive Failure (w' : J → Law (Fin s.r.t.N)) : Prop
  | reply {B : Type} [Fintype B] (R : Round s.r.grid (Fin s.K.N) B)
      (small : Fintype.card B ≤ P.outerDim + 1)
      (cells : ∀ l i, ∃ k hk, (R.boxes l i).I = (s.r.frame.cell k hk).I ∧
        (R.boxes l i).fine = (s.r.frame.cell k hk).fine)
      (l : Hyp J) (selected : 0 < R.π.w l ∧ R.score s.r.frame.labels l ≤ 2*P.ζ)
      (step : Next s.r.t.w w' (R.R l))

omit [Nonempty J] in
theorem failure {w'} (h : s.Failure w') : Failed P s.r.a s.r.t.w w' := by
  cases h with
  | reply R _ _ l selected step =>
    exact .round s.r.grid R l ((R.good_iff s.r.frame.labels l).mpr selected) step

theorem run :
    (∃ x, s.r.query x ∧ InCube x ∧ P.accept x) ∨ ∃ w', s.Failure w' := by
  let r := s.r
  obtain ⟨j⟩ := (inferInstance : Nonempty J)
  letI : Nonempty (Fin r.nc) := ⟨r.frame.labels.tag j (r.frame.ax.atIndex j 0)⟩
  obtain ⟨k,hk,q,hq⟩ | ⟨B,_,R,small,cells⟩ := r.frame.run_stored r.steps s.K r.enough s.L
  · exact Or.inl ⟨_,⟨k,hk,q,rfl⟩,(r.frame.cell k hk).cube r.steps r.enough q,hq⟩
  · obtain ⟨l,hscore⟩ := R.select r.frame.labels
    have hl := (R.good_iff r.frame.labels l).mpr hscore
    obtain ⟨u,hu,fix⟩ := P.fixed_point
    have hv := R.valid hl hu fix
    rw [coarse_dimension,Fintype.card_fin,s.coarse] at small
    exact Or.inr ⟨update hv,.reply R small cells l hscore (fun _ _ => rfl)⟩

end Stage

inductive Schedule (P : Problem J) : State J → ℕ → (J → ℝ) → Prop where
  | hit {b x} (s : Stage P b) (q : s.r.query x) (hx : InCube x) (ok : P.accept x) :
      Schedule P b 1 x
  | next {b n x} (s : Stage P b) {w'} (h : s.Failure w')
      (tail : Schedule P (s.r.after w' (s.failure h)) n x) : Schedule P b (n+1) x

omit [Nonempty J] in
theorem Schedule.path {n x} (h : Schedule P b n x) : Path P b n x := by
  induction h with
  | hit s q hx ok => exact .hit s.r q hx ok
  | next s h _ ih => exact .next s.r (s.failure h) ih

theorem scheduled (P : Problem J) :
    ∃ t ≤ P.budget, ∃ x, Schedule P P.start t x ∧ InCube x ∧ dp P.p (P.F₀ x) x ≤ P.ε ∧
      t*P.Nc*P.Nf ≤ P.queries ∧ t*(1+P.Nc) ≤ P.programs := by
  have go (b : State J) (fuel : ℕ) (h : ¬Failures P b fuel) :
      ∃ t x, Schedule P b t x := by
    induction fuel generalizing b with
    | zero => exact False.elim (h (.empty b))
    | succ n ih =>
      obtain ⟨s⟩ := Stage.build P b
      rcases s.run with ⟨x,hq,hx,ok⟩ | ⟨w',hf⟩
      · exact ⟨1,x,.hit s hq hx ok⟩
      · obtain ⟨t,x,ht⟩ := ih (s.r.after w' (s.failure hf)) (fun tail =>
          h (.more s.r (s.failure hf) tail))
        exact ⟨t+1,x,.next s hf ht⟩
  obtain ⟨t,x,h⟩ := go P.start P.budget (no_full_failure P)
  obtain ⟨ht,hx,hr⟩ := path_soundness h.path
  exact ⟨t,ht,x,h,hx,hr,Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ht),
    Nat.mul_le_mul_right _ ht⟩

end FixedPoint
