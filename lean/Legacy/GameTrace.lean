import Legacy.Tables
import FixedPoint.Invoices

/-! Replay the actual tree of nested game invocations. A box-only step
pays for just the screen and cut. A response step reserves one complete
local kernel, including a cut even on early return. An unused suffix
and the recovery skipped at an early exit leave no receipt. -/
noncomputable section
namespace FixedPoint
open EAH
variable {J : Type} [Fintype J] (P : Problem J)

namespace Ledger

def replay : Ledger → Bill
  | .skip => .work .idle 0
  | .query => .query 1
  | .center _ .wall => .work .screen P.cutWork
  | .center .fine _ => .work .fine P.fineWork
  | .center .coarse _ => .work .coarse P.coarseWork
  | .recover d m => .seq (.lp 1 (pairVariables d m) (pairConstraints d m))
      (.lp m m (Simplex.rows m d))
  | .seq a b => .seq a.replay b.replay

theorem replay_check (z : Ledger) (h : z.fits (max P.nf P.outerDim) (max P.Nf P.Nc)) :
    (z.replay P).Check P.cols P.rows z.queries z.programs
      (z.coarse*P.coarseWork + z.fine*P.fineWork) := by
  induction z with
  | skip => simpa [replay,queries,programs,coarse,fine] using
      (Bill.Check.work (C := P.cols) (R := P.rows) .idle 0)
  | query => simpa [replay,queries,programs,coarse,fine] using
      (Bill.Check.query (C := P.cols) (R := P.rows) 1)
  | recover d m =>
    obtain ⟨a,b,c,e⟩ := P.formats h.1 h.2
    simpa [replay,queries,programs,coarse,fine] using
      (Bill.Check.lp 1 a b).seq (Bill.Check.lp m c e)
  | seq a b ia ib =>
    have g := (ia h.1).seq (ib h.2)
    refine g.raise ?_
    rw [coarse,fine]
    exact le_of_eq (by ring)
  | center level why =>
    cases level <;> cases why <;>
      simp only [replay,queries,programs,coarse,fine,Level.inner,Level.outer,one_mul,
        zero_mul,add_zero,zero_add] <;>
      apply (Bill.Check.work _ _).raise <;> simp only [Problem.coarseWork,Problem.fineWork] <;> omega

theorem reserved (z : Ledger) (h : z.fits (max P.nf P.outerDim) (max P.Nf P.Nc))
    (hf : z.fine ≤ P.Nc*P.Nf) (hc : z.coarse ≤ P.Nc) :
    (z.replay P).Check P.cols P.rows z.queries z.programs
      (P.Nc*P.coarseWork + P.Nc*P.Nf*P.fineWork) :=
  (replay_check P z h).raise (Nat.add_le_add
    (Nat.mul_le_mul_right _ hc) (Nat.mul_le_mul_right _ hf))

end Ledger
namespace Driver.Passes
variable {P} {n q l r : ℕ}

def replay : ∀ {n q l r}, Passes P n q l r → Bill
  | _,_,_,_,.hit z prep split _ _ _ =>
    .seq (.seq (.seq (.work .grid prep) (.work .partition split))
      (.work .median P.postWork)) (z.replay P)
  | _,_,_,_,.update z prep split scores _ _ _ t =>
    .seq (.seq (.seq (.seq (.seq (.work .grid prep) (.work .partition split))
      (.work .median P.postWork)) (z.replay P)) (.work .score scores)) t.replay

theorem accounting (a : Passes P n q l r) :
    a.replay.Check P.cols P.rows q l
      (r+n*P.postWork+n*P.Nc*P.coarseWork+n*P.Nc*P.Nf*P.fineWork) := by
  induction a with
  | hit z p s f c h =>
    have base := (Bill.Check.work (C := P.cols) (R := P.rows) .grid p).seq
      (.work .partition s)
    have ok := (base.seq (.work .median P.postWork)).seq (z.reserved P h f c)
    simp only [Nat.zero_add] at ok
    rw [replay]
    refine ok.raise ?_
    exact le_of_eq (by ring)
  | update z p s scores f c h t ih =>
    have base := (Bill.Check.work (C := P.cols) (R := P.rows) .grid p).seq
      (.work .partition s)
    have ok := (((base.seq (.work .median P.postWork)).seq
      (z.reserved P h f c)).seq (.work .score scores)).seq ih
    simp only [Nat.zero_add,Nat.add_zero] at ok
    rw [Nat.add_comm z.queries,Nat.add_comm z.programs] at ok
    rw [replay]
    refine ok.raise ?_
    exact le_of_eq (by ring)

end Driver.Passes
end FixedPoint
