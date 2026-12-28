import Machine.FnDetail

noncomputable section
namespace FixedPoint.Online.Proof.Rational
open Bits Cells Selection RatGame
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {b : Tariff.Size} {D : Band b} {x y r₀ : ℝ}

open Design
variable {D : ℕ} [NeZero D] {X : Data (Fin D)} {B : Band (Tariff.Finite.capacity X)}
  {b₀ : FixedPoint.State (Fin D)} {w₀ : View b₀} {d : Fin D} {t : (Design.scale X).Mark}
  {l : Hyp (Fin D)}

open Dialog Check

variable {key : Fin D → Fin (scale X).N} {wit : w₀.Witness (scale X) key}

open Finset

def sidePos (s : Bool) : ℕ := if s then 1 else 0

theorem adjVal {n} (k : Fin n) (s : Bool) : (adjEdge k s).val = k.val+sidePos s := by
  cases s <;> rfl

theorem sideCount (X : Data (Fin D)) : Fintype.card (Hyp (Fin D)) ≤ (Tariff.Finite.capacity X).H := by
  rw [hypotheses];exact (Tariff.Finite.fits X).d

def runSides (c : C) := times "j" (r "d") (times "side" 2 c)

omit [NeZero D] in
theorem eachSide {R : ℕ → Point S → Prop} {c : C}
    (len : ⌊val a.mem (r "d")⌋₊ = D) (fuel : D ≤ p.K) (two : 2 ≤ p.K)
    (init : R 0 a) (setJ : ∀ t v, R t v → ∀ i, R t (v.set "j" i))
    (setS : ∀ t v, R t v → ∀ i, R t (v.set "side" i))
    (run : ∀ (l : Hyp (Fin D)) v, R (hypNum l) v →
      num v "j" = l.1.val → num v "side" = sidePos l.2 →
      ∃ y, Runs p c v y ∧ num y "j" = l.1.val ∧ R (hypNum l+1) y) :
    ∃ v, Runs p (runSides c) a v ∧ R (Fintype.card (Hyp (Fin D))) v := by
  rw [hypotheses,Fintype.card_fin]
  refine iterate (R:=fun i => R (2*i)) len fuel init ?_
  intro j lt u h
  let I := fun t (v : Point S) => num v "j" = j ∧ R (2*j+t) v
  have count : ⌊val (u.set "j" j).mem 2⌋₊ = 2 := by change ⌊(2:ℚ)⌋₊=2;norm_num
  have z : I 0 (u.set "j" j) := ⟨rfl,setJ _ _ h _⟩
  have f (t : ℕ) (ht : t < 2) (v) (y : I t v) :
      ∃ k, Runs p c (v.set "side" t) k ∧ I (t+1) k := by
    interval_cases t
    · exact run (⟨j,lt⟩,false) _ (setS _ _ y.2 _) y.1 rfl
    exact run (⟨j,lt⟩,true) _ (setS _ _ y.2 _) y.1 rfl
  obtain ⟨b,go,_,final⟩ := iterate (p:=p) (s:="side") (R:=I) count two z f
  exact ⟨b,go,final⟩

theorem bothSides (w : w₀.Witness (scale X) key)
    (f : Fin D → (scale X).Edge → ℝ)
    (zero : ∀ d e, w.c d e = 0 → f d e = 0) :
    ∑ i : Hyp (Fin D), f i.1 (adjEdge (key i.1) i.2) = ∑ d, ∑ e, f d e := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl ?_
  intro d _
  have diff := adjDistinct (key d)
  have two : ∑ e ∈ ({(key d).castSucc,(key d).succ} : Finset (scale X).Edge), f d e = ∑ e, f d e := by
    apply sum_subset (subset_univ _)
    intro e _ out
    simp only [mem_insert,mem_singleton,not_or] at out
    exact zero _ _ ((w.signs d).2.2 _ out.1 out.2)
  rw [← two,sum_pair diff,Fintype.sum_bool,add_comm];rfl

end FixedPoint.Online.Proof.Rational
