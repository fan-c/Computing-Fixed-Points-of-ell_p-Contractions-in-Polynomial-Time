import FixedPoint.RateArithmetic
import FixedPoint.Samples
import FixedPoint.FiniteScans

/-! Form the coarse rows and select a supported hypothesis by the
coordinate maximum of its stored average row. -/
noncomputable section
open Finset
namespace FixedPoint
open EAH Features

namespace Scalar
variable {J E C H : Type} [Fintype J] [Fintype E] [Fintype C] [DecidableEq C]
  [Fintype H] [DecidableEq H] (tag : J → E → C) (c z : J → E → ℝ) (l : H) (S : ℕ)

def slopes := table fun i : Columns H J C S =>
  let j := i.2.1
  if l = i.1 then
    Scalar.sum univ fun e =>
      if tag j e = i.2.2.1 then (reg (c j e)).mul (feature (z j e) i.2.2.2) else reg 0
  else reg 0

theorem slopes_eq : (slopes tag c z l S).val = gradient tag c z l := by
  funext i
  simp only [slopes,table,gradient,Features.slope]
  split
  · simp only [Scalar.sum]
    apply sum_congr rfl
    intro e _
    split <;> simp only [mul,reg,feature_eq]
  · rfl

theorem slopes_ops :
    (slopes tag c z l S).ops ≤ Fintype.card (Columns H J C S)*(Fintype.card E*(S+3)) := by
  apply table_ops
  intro i
  dsimp only
  split
  · refine le_trans ?_ (show (∑ _ : E, (S+3)) = _ by simp).le
    apply sum_le_sum
    intro e _
    have := feature_ops (z i.2.1 e) i.2.2.2
    dsimp only
    split <;> simp only [mul,reg] <;> omega
  · exact Nat.zero_le _

variable {B I : Type} [Fintype B] [Fintype I]

def extreme (box : Box I) (μ : Law B) (g : B → I → ℝ) :=
  table fun i =>
    let x := Scalar.sum univ fun b => (reg (μ.w b)).mul (reg (g b i))
    branch (reg 0) x (fun _ => reg (box.hi i)) (fun _ => reg (box.lo i))

theorem extreme_eq (box : Box I) (μ : Law B) (g : B → I → ℝ) :
    (extreme box μ g).val = box.corner (fun i => μ.avg (fun b => g b i)) := by
  funext i
  simp only [extreme,table,Scalar.sum,branch,mul,reg,Box.corner,Law.avg]
  split <;> rfl

theorem extreme_ops (box : Box I) (μ : Law B) (g : B → I → ℝ) :
    (extreme box μ g).ops ≤ Fintype.card I*(2*Fintype.card B+1) := by
  apply table_ops
  intro i
  simp only [branch,Scalar.sum,reg,mul,sum_const,card_univ,smul_eq_mul]
  split <;> simp only <;> omega

end Scalar

namespace Round
open Scalar
variable {J E A C B X : Type} [Fintype J] [DecidableEq J] [Fintype E]
  [DecidableEq E] [Fintype A] [Fintype C] [DecidableEq C] [Fintype B] [Fintype X]
  {P : Problem J} {a : Atoms J A} {w : J → Law A} {g : Grid P a w E}

variable (r : Round g X B) (L : Labels g C) (l : Hyp J)

def tally (u : B → CoarseKeys J C g.S → ℝ) (v : CoarseKeys J C g.S → ℝ) :=
  Scalar.sum univ fun b =>
    let val := Scalar.sum univ fun i => (reg (u b i)).mul (reg (v i))
    let offset := (reg g.margin).mul (penalty (r.boxes l b).c g.α)
    (reg ((r.μ l).w b)).mul (val.add offset)

def blockScore :=
  (table fun b => slopes L.tag (r.boxes l b).c (Frame.normal g) l g.S).bind fun u =>
    (extreme L.box (r.μ l) u).bind (tally r l u)

theorem blockScore_eq : (r.blockScore L l).val = r.score L l := by
  simp only [blockScore,Scalar.bind,table,slopes_eq,extreme_eq]
  rfl

def blockOps (k b e d s : ℕ) :=
  b*(k*(e*(s+3))) + (k*(2*b+1) + b*(k*2+(d*(e*3+1)+1)+3))

theorem blockScore_ops : (r.blockScore L l).ops ≤
    blockOps (Fintype.card (CoarseKeys J C g.S)) (Fintype.card B) (Fintype.card E)
      (Fintype.card J) g.S := by
  let t := table fun b => slopes L.tag (r.boxes l b).c (Frame.normal g) l g.S
  have h := table_ops fun b => slopes_ops L.tag (r.boxes l b).c (Frame.normal g) l g.S
  have c := extreme_ops L.box (r.μ l) t.val
  refine Nat.add_le_add h (Nat.add_le_add c ?_)
  simp only [tally,Scalar.sum,reg,mul,add,penalty_ops,sum_const,card_univ,smul_eq_mul,zero_add]
  exact le_of_eq (by ring)

theorem block_bound {n k b e d s : ℕ} (ha : 1 ≤ n) (hk : k ≤ n) (hb : b ≤ n)
    (he : e ≤ n) (hd : d ≤ n) (hs : s ≤ n) :
    blockOps k b e d s ≤ 24*n^4 := by
  calc
    _ ≤ blockOps n n n n n := by unfold blockOps;gcongr
    _ ≤ _ := by
      have h₁ : n^1 ≤ n^4 := pow_le_pow_right₀ ha (by decide)
      have h₂ : n^2 ≤ n^4 := pow_le_pow_right₀ ha (by decide)
      have h₃ : n^3 ≤ n^4 := pow_le_pow_right₀ ha (by decide)
      unfold blockOps
      nlinarith [Nat.zero_le (n^4)]

def scores := table (r.blockScore L)

theorem scores_eq : (r.scores L).val = r.score L := funext (r.blockScore_eq L)

def selectIndex [Nonempty J] :
    {i : Hyp J // 0 < r.π.w i ∧ r.score L i ≤ 2*P.ζ} := by
  let v := (r.scores L).val
  have h : ∃ i, 0 < r.π.w i ∧ v i ≤ 2*P.ζ := by
    unfold v
    rw [r.scores_eq]
    exact r.select L
  let i := Scan.first (fun i => 0 < r.π.w i ∧ v i ≤ 2*P.ζ) h
  refine ⟨i.val,?_⟩
  rw [← r.scores_eq]
  exact i.property

end Round
end FixedPoint
