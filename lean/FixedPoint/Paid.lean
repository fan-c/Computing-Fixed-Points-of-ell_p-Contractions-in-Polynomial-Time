import FixedPoint.BoxMachine
import FixedPoint.Problem

/-! Dynamic game receipts. Every visited center records its branch.
The projected response contains any nested receipts, followed by a
single branch record. Recovery records the actual LP input dimensions. -/
noncomputable section
open Finset
namespace FixedPoint
universe u v

inductive Level where
  | fine | coarse

def Level.inner : Level → ℕ | .fine => 1 | .coarse => 0
def Level.outer : Level → ℕ | .fine => 0 | .coarse => 1

inductive Exit where
  | wall | hit | flat | normal

inductive Ledger where
  | skip
  | query
  | recover (d m : ℕ)
  | center (level : Level) (exit : Exit)
  | seq (left right : Ledger)

namespace Ledger

def queries : Ledger → ℕ
  | .query => 1
  | .seq a b => a.queries + b.queries
  | _ => 0

def programs : Ledger → ℕ
  | .recover _ m => 1 + m
  | .seq a b => a.programs + b.programs
  | _ => 0

def fine : Ledger → ℕ
  | .center e _ => e.inner
  | .seq a b => a.fine + b.fine
  | _ => 0

def coarse : Ledger → ℕ
  | .center e _ => e.outer
  | .seq a b => a.coarse + b.coarse
  | _ => 0

def fits (d m : ℕ) : Ledger → Prop
  | .recover i k => i ≤ d ∧ k ≤ m
  | .seq a b => a.fits d m ∧ b.fits d m
  | _ => True

theorem widen {d m D M : ℕ} (z : Ledger) (h : z.fits d m) (hd : d ≤ D) (hm : m ≤ M) :
    z.fits D M := by
  induction z with
  | recover i k => exact ⟨h.1.trans hd,h.2.trans hm⟩
  | seq a b ia ib => exact ⟨ia h.1,ib h.2⟩
  | _ => trivial

end Ledger

structure Paid (q l f c d m : ℕ) (α : Type u) where
  val : α
  log : Ledger
  q_ok : log.queries ≤ q
  l_ok : log.programs ≤ l
  f_ok : log.fine ≤ f
  c_ok : log.coarse ≤ c
  sized : log.fits d m

namespace Paid
variable {q l f c d m r s a b D M : ℕ} {α : Type u} {β : Type v}

def queries (z : Paid q l f c d m α) := z.log.queries
def programs (z : Paid q l f c d m α) := z.log.programs

def free (x : α) : Paid q l f c d m α :=
  ⟨x,.skip,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,trivial⟩

def map (z : Paid q l f c d m α) (g : α → β) : Paid q l f c d m β :=
  ⟨g z.val,z.log,z.q_ok,z.l_ok,z.f_ok,z.c_ok,z.sized⟩

def bind (z : Paid q l f c d m α) (g : α → Paid r s a b d m β) :
    Paid (q+r) (l+s) (f+a) (c+b) d m β :=
  let y := g z.val
  ⟨y.val,.seq z.log y.log,Nat.add_le_add z.q_ok y.q_ok,Nat.add_le_add z.l_ok y.l_ok,
    Nat.add_le_add z.f_ok y.f_ok,Nat.add_le_add z.c_ok y.c_ok,⟨z.sized,y.sized⟩⟩

def resize (z : Paid q l f c d m α) (hq : q = r) (hl : l = s)
    (hf : f = a) (hc : c = b) (hd : d ≤ D) (hm : m ≤ M) : Paid r s a b D M α :=
  ⟨z.val,z.log,z.q_ok.trans_eq hq,z.l_ok.trans_eq hl,z.f_ok.trans_eq hf,z.c_ok.trans_eq hc,
    z.log.widen z.sized hd hm⟩

def visit (z : Paid q l f c d m α) (e : Level) (reason : α → Exit) :
    Paid q l (f+e.inner) (c+e.outer) d m α :=
  ⟨z.val,.seq z.log (.center e (reason z.val)),z.q_ok,z.l_ok,
    Nat.add_le_add z.f_ok le_rfl,Nat.add_le_add z.c_ok le_rfl,⟨z.sized,trivial⟩⟩

def thenLP (z : Paid q l f c d m α) (g : α → Paid 0 s 0 0 d m β) : Paid q (l+s) f c d m β :=
  z.bind g

def query {J : Type} [Fintype J] (P : Problem J) (x : J → ℝ) :
    Paid 1 0 0 0 d m {y // y = P.F₀ x} :=
  ⟨⟨P.F₀ x,rfl⟩,.query,le_rfl,le_rfl,le_rfl,le_rfl,trivial⟩

def recover {I A : Type} [Fintype I] [Fintype A] [Nonempty A]
    (O : EAH.Oracle) (P : EAH.Box I) (U : EAH.Rows I A)
    (valid : ∀ i, P.lo i ≤ P.hi i) (hd : Fintype.card I ≤ d) (hm : Fintype.card A ≤ m) :
    Paid 0 (1+Fintype.card A) 0 0 d m (EAH.LP P U) :=
  ⟨O.recover P U valid,.recover (Fintype.card I) (Fintype.card A),le_rfl,le_rfl,
    le_rfl,le_rfl,⟨hd,hm⟩⟩

end Paid
end FixedPoint
