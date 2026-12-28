import FixedPoint.WeightTables
import FixedPoint.CoarseArithmetic

/-! Loop retaining only the profile data for subdivision tests. -/
noncomputable section
namespace FixedPoint
open EAH Features
variable {J : Type} [Fintype J] [Nonempty J] [DecidableEq J]
  {P : Problem J} (O : EAH.Oracle)

namespace Stage
variable {b : State J}

structure More (P : Problem J) (b : State J) (s : Stage P b) (n : ℕ) where
  w : J → Law (Fin s.r.t.N)
  fail : s.Failure w
  mem : Store P (s.r.after w (s.failure fail)) (n+1)
  scoreOps : ℕ
  scoreCost : ∃ (B : Type) (_ : Fintype B) (R : Round s.r.grid (Fin s.K.N) B),
    Fintype.card B ≤ P.outerDim+1 ∧ (R.scores s.r.frame.labels).ops = scoreOps

def playStored {n : ℕ} (t : Store P b n) (s : Stage P b) :
    Paid (P.Nc*P.Nf) (P.Nc*(1+P.Nf)+(1+P.Nc))
      (P.Nc*P.Nf) P.Nc (max P.nf P.outerDim) (max P.Nf P.Nc)
      ({x : J → ℝ // s.r.query x ∧ InCube x ∧ P.accept x} ⊕ More P b s n) := by
  classical
  let r := s.r
  letI : Nonempty (Fin r.nc) := ⟨⟨0,s.coarse.symm ▸ P.nc_pos⟩⟩
  have sz : s.K.N = calls (Fintype.card (FineKeys J r.grid.S)) P.ζ := by
    rw [s.inner,fine_dimension];rfl
  have c : calls (Fintype.card (CoarseKeys J (Fin r.nc) r.grid.S)) P.ζ = P.Nc := by
    rw [coarse_dimension,Fintype.card_fin,show r.nc = P.nc from s.coarse];rfl
  let run := Frame.play O r.frame r.steps s.K r.enough sz
  refine (run.resize (by rw [c,s.inner]) (by rw [c,s.inner])
    (by rw [c,s.inner]) c
    (by rw [fine_dimension,coarse_dimension,Fintype.card_fin,show r.nc = P.nc from s.coarse];exact le_rfl)
    (by rw [c,s.inner])).map ?_
  rintro (done|z)
  · exact .inl done
  let R := z.R
  let l := R.selectIndex r.frame.labels
  have hn : ∀ j u, 0 ≤ R.R l.val j u := by
    obtain ⟨v,hv,fix⟩ := P.fixed_point
    exact (R.valid ((R.good_iff r.frame.labels l.val).mpr l.property) hv fix).nonneg
  have small := z.sparse
  rw [coarse_dimension,Fintype.card_fin] at small
  change Fintype.card z.B ≤ 2 * Fintype.card J *
    (Fintype.card J * s.r.nc * (2*s.r.grid.S+1))+1 at small
  have small' : Fintype.card z.B ≤ P.outerDim+1 := small.trans_eq (by rw [s.coarse];rfl)
  exact .inr ⟨fun j => (r.t.w j).step (R.R l.val j) (hn j),
    .reply R small' z.retained l.val l.property (fun _ _ => rfl),
    t.append s R l.val small' z.retained l.property hn,
    (R.scores r.frame.labels).ops, ⟨z.B,inferInstance,R,small',rfl⟩⟩

end Stage

namespace Resident
open Driver
variable (P : Problem J) (prepare : ∀ {b : State J} {n}, Store P b n → Stage P b)

def loop : (fuel : ℕ) → (b : State J) → (i : ℕ) → Store P b i → (¬Failures P b fuel) → Output P b
  | 0, b, _, _, h => False.elim (h (.empty b))
  | n+1, b, _, m, h => by
    let s := prepare m
    let z := Stage.playStored O m s
    rcases z.val with hit|⟨w,fail,mem,scores,_⟩
    · exact ⟨1,hit.val,.hit s hit.property.1 hit.property.2.1 hit.property.2.2,z.queries,z.programs,m.prepareOps+m.splitOps,
        .hit z.log _ _ z.f_ok z.c_ok z.sized,
        by rw [one_mul];exact z.q_ok,by rw [one_mul];exact z.l_ok⟩
    · let tail := loop n (s.r.after w (s.failure fail)) _ mem
        (fun rest => h (.more s.r (s.failure fail) rest))
      refine ⟨tail.rounds+1,tail.x,.next s fail tail.trace,tail.queries+z.queries,
        tail.programs+z.programs,m.prepareOps+m.splitOps+scores+tail.profileCharge,
        .update z.log _ _ _ z.f_ok z.c_ok z.sized tail.visits,?_,?_⟩
      · rw [Nat.succ_mul];exact Nat.add_le_add tail.q_ok z.q_ok
      · rw [Nat.succ_mul];exact Nat.add_le_add tail.l_ok z.l_ok

def solve := loop O P prepare P.budget P.start 0 (Store.start P) (no_full_failure P)

theorem sound :
    let r := solve O P prepare
    r.rounds ≤ P.budget ∧ InCube r.x ∧ dp P.p (P.F₀ r.x) r.x ≤ P.ε ∧
    ((r.rounds*P.Nc*P.Nf:ℕ):ℝ) ≤ P.bound 740 :=
  let h := (solve O P prepare).trace.headline
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩

end Resident
end FixedPoint
