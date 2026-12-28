import FixedPoint.RationalEAH
import FixedPoint.RationalInterpolation

noncomputable section
open Finset
namespace FixedPoint.RatGame
open EAH
open Draft (Shape Span)
def query {J : Type} [Fintype J] {d m : ℕ} (P : Data J) (x : J → ℝ) :
    Paid 1 0 0 0 d m {y // y = P.O x} :=
  ⟨⟨P.O x,rfl⟩,.query,le_rfl,le_rfl,le_rfl,le_rfl,trivial⟩


variable {J E : Type} [Fintype J] [Nonempty J] [DecidableEq J] [Fintype E] [DecidableEq E]
  {P : Data J} (s : Shape (P.p-1) P.z)
  (v : J → E → ℝ) (hv : ∀ j e, v j e ∈ Set.Icc (0:ℝ) 1) (I : Cell J E) (hi : I.Proper v)

abbrev Success (P : Data J) := {x : J → ℝ // InCube x ∧ P.test x}

structure Boundary (P : Data J) (v : J → E → ℝ) (I : Cell J E) where
  c : J → E → ℝ
  mass : ∀ j, ∑ e, |c j e| ≤ 1
  signs : ∀ j, c j (I.lo j) ≤ 0 ∧ 0 ≤ c j (I.hi j) ∧
    ∀ e, e ≠ I.lo j → e ≠ I.hi j → c j e = 0
  ends : ∀ j e, v j e = 0 ∨ v j e = 1 → c j e = 0
  lower : ∀ z, InCube z → P.F z = z → ∀ y, InCube y → P.close z y →
    (∀ j, ¬ (v j (I.lo j) ≤ y j ∧ y j ≤ v j (I.hi j))) →
    3/4*P.μ ≤ pairing c (fun j e => V (P.p-1) (y j-v j e))

def cell (j : J) : Span :=
  ⟨v j (I.lo j),v j (I.hi j),(hv j _).1,hi j,(hv j _).2⟩

namespace Inner
abbrev Key := J × s.Key
def B : Box (Key s) := ⟨fun _ => -2,fun _ => 2⟩
def dim := Fintype.card (Key s)
def steps := calls (dim s) P.fee

def point (u : J → s.Site) (j : J) := s.xI (cell v hv I hi j) (u j)

omit [DecidableEq J] [Nonempty J] [Fintype E] [DecidableEq E] in
theorem cube (u : J → s.Site) : InCube (point s v hv I hi u) :=
  fun j => Span.unit (s.in_cellI (cell v hv I hi j) (u j))

def gradient (u : J → s.Site) (x g : J → ℝ) (i : Key s) :=
  I.par v x g i.1 * s.φI (cell v hv I hi i.1) (u i.1) i.2

structure Sample where
  site : J → s.Site
  x : J → ℝ
  g : J → ℝ
  row : Key s → ℝ
  isPoint : x = point s v hv I hi site
  value : g = P.residual x
  rejected : ¬P.test x
  saved : row = gradient s v hv I hi site x g

def rows : Rows (Key s) (Sample s v hv I hi) where
  c _ := 0
  g a := a.row
  bounded a i := by
    have hx : InCube a.x := a.isPoint.symm ▸ cube s v hv I hi a.site
    have hg := (split_bounds (x := a.x i.1) (hi i.1) (P.unit hx i.1)).2.2.2
    rw [a.saved,gradient,a.value,abs_mul]
    exact (mul_le_one₀ hg (abs_nonneg _) (s.entryI _ _ _)).trans (by norm_num)

omit [DecidableEq J] [Fintype E] [DecidableEq E] in
theorem readout (a : Sample s v hv I hi) (q : Key s → ℝ) :
    (rows s v hv I hi).u a q =
    ∑ j, I.par v a.x a.g j *
      Shape.dot (s.φI (cell v hv I hi j) (a.site j)) (fun i => q (j,i)) := by
  rw [Rows.u,Fintype.sum_prod_type]
  simp only [rows,a.saved,gradient,Shape.dot,zero_add,mul_assoc,mul_sum]

def answer : Forward.Answer 1 0 0 0 (dim s) (steps s)
    (B s) (rows s v hv I hi) 0 (Success P) := by
  intro q _
  let u := fun j => (s.respondI (cell v hv I hi j) (fun a => q (j,a))).val
  let x := point s v hv I hi u
  have hx := cube s v hv I hi u
  refine (query P x).map ?_
  intro y
  let g := fun j => (1-P.γ)*y.val j-x j
  have hg : g = P.residual x := by unfold g;rw [y.property];rfl
  by_cases hit : (∑ j,P.score |g j|) ≤ (if P.p-1 = (⌊P.p-1⌋₊:ℝ) then (1:ℝ) else 3/4)*P.score (P.ε/2)
  · rw [hg] at hit;exact .inl ⟨x,hx,hit⟩
  have fail : ¬P.test x := by rw [hg] at hit;exact hit
  let sample : Sample s v hv I hi :=
    ⟨u,x,g,gradient s v hv I hi u x g,rfl,hg,fail,rfl⟩
  refine .inr ⟨sample,?_⟩
  rw [readout]
  apply le_trans _ (show (Fintype.card J:ℝ)*0 ≤ 0 by simp)
  apply I.response v hi (g := g) (by rw [hg];exact P.unit hx) le_rfl
  intro j
  rcases (s.respondI (cell v hv I hi j) (fun a => q (j,a))).property with h|h|h
  · exact Or.inl h
  · exact Or.inr (.inl h)
  · exact Or.inr (.inr (abs_nonpos_iff.mpr h))

def extract (z : Certificate (B s) (rows s v hv I hi) P.fee (steps s)) :
    Boundary P v I := by
  let xs := fun i => (z.ms i).x
  let gs := fun i => (z.ms i).g
  have cx (i) : InCube (xs i) := by unfold xs;rw [(z.ms i).isPoint];exact cube s v hv I hi _
  have eg : gs = fun i => P.residual (xs i) := funext fun i => (z.ms i).value
  let cs := (Scalar.certificate I v z.μ xs gs).val
  have ec : cs = I.cert v z.μ xs gs := Scalar.certificate_eq _ _ _ _ _
  refine ⟨cs,?_,?_,?_,?_⟩
  · rw [ec,eg];exact I.cert_mass v z.μ xs _ hi (fun i => P.unit (cx i))
  · rw [ec];exact I.cert_sign v z.μ xs gs hi
  · rw [ec,eg]
    exact I.cert_cube v z.μ xs (fun i => P.H (xs i)) (fun i => P.report (cx i)) hv hi
  intro a ha fix y hy near miss
  let q := fun i : Key s => s.psi (cell v hv I hi i.1) (y i.1) i.2
  have ok : (B s).inside q := fun i => abs_le.mp (s.psi_bound _ (hy i.1) i.2)
  have game := z.bound q ok
  rw [ec]
  let atSample := fun i j => Shape.dot (s.φI (cell v hv I hi j) ((z.ms i).site j))
    (s.psi (cell v hv I hi j) (y j))
  have avgGood : z.μ.avg (fun k => ∑ j, I.par v (xs k) (gs k) j * atSample k j) ≤ 2*P.fee := by
    apply le_trans _ game
    apply z.μ.mono
    intro i
    rw [readout]
  have error (k j) :
      |V (P.p-1) (y j-xs k j) - atSample k j| ≤ P.z := by
    unfold xs
    rw [(z.ms k).isPoint]
    exact s.accurateI _ _ (hy j) (miss j)
  rw [show (fun j e => V (P.p-1) (y j - v j e)) =
    (fun j e => (fun j x => V (P.p-1) (y j - x)) j (v j e)) from rfl,
    I.cert_identity v z.μ xs gs (fun j x => V (P.p-1) (y j-x))]
  have mint : P.μ ≤ z.μ.avg (fun k => ∑ j, gs k j*V (P.p-1) (y j-xs k j)) := by
    rw [eg]
    exact z.μ.ge fun k => P.rejected (cx k) ha fix (z.ms k).rejected near
  have diff : z.μ.avg (fun k => ∑ j, I.par v (xs k) (gs k) j * V (P.p-1) (y j-xs k j)) -
      z.μ.avg (fun k => ∑ j, I.par v (xs k) (gs k) j * atSample k j) ≤ Fintype.card J * P.z := by
    rw [← Law.sub]
    apply z.μ.le
    intro k
    rw [← sum_sub_distrib]
    refine (sum_le_sum (g := fun _ => P.z) (fun j _ => ?_)).trans_eq (by simp)
    rw [← mul_sub]
    apply (le_abs_self _).trans
    rw [abs_mul]
    have g : |gs k j| ≤ 1 := by rw [eg];exact P.unit (cx k) j
    exact (mul_le_of_le_one_left (abs_nonneg _) (split_bounds (hi j) g).2.2.2).trans (error k j)
  have b := mul_le_mul_of_nonneg_right (Problem.d_one (J := J)) P.z_pos.le
  unfold Data.fee at avgGood
  linarith [P.dz]

def play (O : Engine) :
    Paid (steps s) (1+steps s) (steps s) 0 (dim s) (steps s)
      (Success P ⊕ Boundary P v I) := by
  let run := O.play .fine (by intro i;norm_num [B]) (answer s v hv I hi)
    le_rfl le_rfl P.fp P.fs (by intro i;norm_num [B])
  refine (run.resize (Nat.mul_one _) (by rw [Nat.mul_zero,Nat.zero_add];rfl)
    (by simp [Level.inner,steps,dim]) (by simp [Level.outer]) le_rfl le_rfl).map ?_
  exact Sum.map id (extract s v hv I hi)

end Inner
end FixedPoint.RatGame
