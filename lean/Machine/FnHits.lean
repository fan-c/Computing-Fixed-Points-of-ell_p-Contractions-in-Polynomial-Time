import Machine.FnSplitAxis

noncomputable section
namespace FixedPoint.Online.Proof.Rational
open Bits Cells Selection RatGame
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {b : Tariff.Size} {D : Band b} {x y r₀ : ℝ}

open Design
variable [NeZero p.x.d] {P : Problem (Fin p.x.d)} {level : ℕ}
  {z : Bank (Design.scale (rounded P p.x.snap)) (n+1)}

open Games Dialog
variable {ms : List (boxGame p P level z).M}
  {q : View.Key (scale (rounded P p.x.snap)) → ℝ}
  {χ : Interior (scale (rounded P p.x.snap)) → Bool}

open Check Finset
variable {c₀ : (boxGame p P level z).Cert} {l : Hyp (Fin p.x.d)}

variable {r₀' : List ℚ} {i₀ : View.Coord (scale (rounded P p.x.snap))}

open Slices
variable {d : Fin p.x.d} {e : (scale (rounded P p.x.snap)).Edge}
  {t : z.view.Ticket (scale (rounded P p.x.snap))}

theorem sumFlags {I : Type} [Fintype I] (f : I → ℝ) (h : ∀ i, 0 ≤ f i) (Q : I → Prop) :
    0 < ∑ i, f i * flag (Q i) ↔ ∃ i, 0 < f i ∧ Q i := by
  constructor
  · intro hp
    by_contra bad
    apply hp.not_ge
    refine sum_nonpos ?_
    intro i _
    by_cases e : Q i
    · rw [flag_yes e,mul_one];exact le_of_not_gt (fun gt => bad ⟨i,gt,e⟩)
    rw [flag_no e,mul_zero]
  rintro ⟨i,gt,e⟩
  apply lt_of_lt_of_le _ (single_le_sum (f:=fun i => f i * flag (Q i))
    (fun i _ => mul_nonneg (h i) (flag_nonneg _)) (mem_univ i))
  dsimp only
  rw [flag_yes e,mul_one];exact gt

def rowHit (ms : List (boxGame p P level z).M) (d : Fin p.x.d) (x : ℝ) (i : Fin ms.length) :=
  let s := scale (rounded P p.x.snap)
  let k := (ms.get i).index d
  z.view.v s d k.castSucc ≤ x ∧ x ≤ z.view.v s d k.succ

def touched (ms : List (boxGame p P level z).M) (r : List ℚ) (l : Hyp (Fin p.x.d))
    (d : Fin p.x.d) (x : ℝ) (k : ℕ) :=
  ∃ i : Fin ms.length, i.val < k ∧ 0 < post ms r l i ∧ rowHit ms d x i

theorem touchNext (ms : List (boxGame p P level z).M) (r : List ℚ) (l : Hyp (Fin p.x.d))
    (d : Fin p.x.d) (x : ℝ) (k : Fin ms.length) :
    touched ms r l d x (k.val+1) ↔ touched ms r l d x k.val ∨
      (0 < post ms r l k ∧ rowHit ms d x k) := by
  constructor
  · rintro ⟨i,lt,h⟩
    rcases (Nat.le_of_lt_succ lt).eq_or_lt with e|e
    · have : i=k := Fin.ext e
      subst i;exact .inr h
    exact .inl ⟨i,e,h⟩
  rintro (⟨i,lt,h⟩|h)
  · exact ⟨i,by omega,h⟩
  exact ⟨k,Nat.lt_succ_self _,h⟩

set_option maxHeartbeats 1400000 in
theorem touchedEq (g : Final (boxGame p P level z) ms r₀' c₀) (pick : Pick.Minimum c₀ l)
    (d : Fin p.x.d) (x : ℝ) :
    let t := Pick.ticket c₀ l pick
    touched ms r₀' l d x ms.length ↔ ∃ i, t.inc i d x := by
  intro t
  let s := scale (rounded P p.x.snap)
  have all : touched ms r₀' l d x ms.length ↔ ∃ i, 0 < post ms r₀' l i ∧ rowHit ms d x i :=
    ⟨fun ⟨i,_,h⟩ => ⟨i,h⟩,fun ⟨i,h⟩ => ⟨i,i.isLt,h⟩⟩
  have active (i : t.A) : 0 < t.μ.w i := i.property
  have hit := postLaw g pick (fun k _ => flag (z.view.v s d (k d).castSucc ≤ x ∧
    x ≤ z.view.v s d (k d).succ))
  rw [all,← sumFlags _ (postNonneg g l)]
  change 0 < ∑ i, post ms r₀' l i * flag (rowHit ms d x i) ↔ _
  have eq : t.μ.avg (fun i => flag (t.inc i d x)) =
      ∑ i, post ms r₀' l i * flag (rowHit ms d x i) := hit
  rw [← eq,Law.avg,sumFlags _ t.μ.pos]
  constructor
  · rintro ⟨i,_,e⟩;exact ⟨i,e⟩
  rintro ⟨i,e⟩;exact ⟨i,active i,e⟩

end FixedPoint.Online.Proof.Rational
