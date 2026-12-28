import FixedPoint.OpQuantile
import FixedPoint.OpPower

noncomputable section
open Finset
namespace FixedPoint.Tariff.Can
variable {b : Size} {R : Ports} {k l : ℕ} {I : Type}

def firstPhysical {p : I → Prop} [DecidablePred p] (table : List I) (h : ∃ i ∈ table, p i)
    (m : table.length ≤ b.H) (u : ∀ i, Can b R k (flag (p i)))
    (f : {i // p i} → ℝ) (v : ∀ i, Can b R l (f i)) :
    Can b R (max k l+2) (f (Scan.firstOn p table h)) := by
  have fold (a : List I) (e : ∃ i ∈ a, p i) :
      Steps b R (f (Scan.firstOn p a e)) (b.H^l+a.length*(b.H^k+1)) := by
    induction a with
    | nil => simp at e
    | cons i a ih =>
      rw [Scan.firstOn,List.length_cons,Nat.succ_mul]
      apply Steps.pad (n := b.H^k + (b.H^l+a.length*(b.H^k+1)) + 1)
      · apply Steps.branch (u i)
        · intro q
          rw [dif_pos q]
          exact Steps.pad (v _) (Nat.le_add_right _ _)
        · intro q
          rw [dif_neg q]
          exact ih _
      · omega
  apply Steps.pad (fold _ _)
  exact scan_bound _ m _ _

def strictWinner [Fintype I] (m : Fintype.card I ≤ b.H)
    (f : I → ℝ) (u : ∀ i, Can b R k (f i))
    (g : I → ℝ) (v : ∀ i, Can b R l (g i))
    (a : List I) (e : a.length ≤ Fintype.card I) (i : I) :
    Can b R (max (k+1) l+2) (g (RatGame.Scale.prefer f i a)) := by
  have fold (a : List I) (i : I) :
      Steps b R (g (RatGame.Scale.prefer f i a)) (b.H^l+a.length*(b.H^(k+1)+1)) := by
    induction a generalizing i with
    | nil => simpa only [RatGame.Scale.prefer,List.length_nil,zero_mul,add_zero] using (show Steps b R _ _ from v i)
    | cons j a ih =>
      rw [RatGame.Scale.prefer,List.length_cons,Nat.succ_mul]
      have t : Can b R (k+1) (flag (f j < f i)) := by simpa using (u j).lt (u i)
      apply Steps.pad (n := b.H^(k+1)+(b.H^l+a.length*(b.H^(k+1)+1))+1)
      · apply Steps.branch t
        · intro h;rw [if_pos h];exact ih _
        · intro h;rw [if_neg h];exact ih _
      · omega
  exact Steps.pad (fold a i) (scan_bound _ (e.trans m) _ _)

end FixedPoint.Tariff.Can

namespace FixedPoint.Tariff.Finite

open RatGame RatGame.View Can
variable {J : Type} [Fintype J] [Nonempty J] {P : Data J} {s : Scale (P.p-1) P.z}
  {b : Size} {R U : Ports}

omit [Nonempty J]

structure Header (s : Scale (P.p-1) P.z) (R : Ports) where
  p : P.p ∈ₚ R
  acc : P.ε ∈ₚ R
  discount : P.γ ∈ₚ R
  margin : P.μ ∈ₚ R
  fee : P.fee ∈ₚ R
  tol : P.z ∈ₚ R
  rad : s.ρ ∈ₚ R
  near : s.t ∈ₚ R
  mesh : s.shape.h ∈ₚ R
  bits : (P.bits:ℝ) ∈ₚ R
  count : (s.N:ℝ) ∈ₚ R
  degree : (s.shape.n:ℝ) ∈ₚ R
  tags : (s.shape.k:ℝ) ∈ₚ R
  horizon : (P.rounds:ℝ) ∈ₚ R
  precision : (s.m:ℝ) ∈ₚ R
  levels : (Draft.layers s.t s.ρ:ℝ) ∈ₚ R
  order : s.m = P.Mbits

def Header.mono (a : Header s R) (h : R ⊑ₚ U) : Header s U :=
  ⟨h a.p,h a.acc,h a.discount,h a.margin,h a.fee,h a.tol,h a.rad,h a.near,h a.mesh,
    h a.bits,h a.count,h a.degree,h a.tags,h a.horizon,h a.precision,h a.levels,a.order⟩

theorem Fits.floor (f : Fits b s) : ⌊P.p-1⌋₊ ≤ b.H := by
  have u := Nat.floor_mono (show P.p-1 ≤ P.p by linarith)
  exact u.trans ((Nat.floor_le_ceil _).trans (by have := f.exp;omega))

theorem Fits.limits (f : Fits b s) :
    ⌈1/s.ρ⌉₊ ≤ b.H ∧ Draft.layers s.t s.ρ+1 ≤ b.H := by
  have a := f.marks
  simp only [Scale.Mark,Fintype.card_sum,Fintype.card_fin,Fintype.card_option,
    Fintype.card_prod,Fintype.card_bool] at a
  constructor <;> omega

variable {d : State J} {w : View d}

structure Frame (b : Size) (R : Ports) (s : Scale (P.p-1) P.z) (w : View d) where
  fits : Fits b s
  head : Header s R
  stored : ∀ j, Stored b R (w.axis j)

namespace Frame
variable (a : Frame b R s w)
include a

def mono (h : R ⊑ₚ U) : Frame b U s w :=
  ⟨a.fits,a.head.mono h,fun j => (a.stored j).mono h⟩

def point (j : J) (e : s.Edge) : Can b R 16 (w.v s j e) := by
  have n : s.N ≤ b.H := by have := a.fits.edges;omega
  exact (a.stored j).quantile (w.valid j)
    ((nat _ ((Nat.le_of_lt_succ e.isLt).trans n)).div (nat _ n)) _ _

def med (j : J) : Can b R 14 (w.m j) := (a.stored j).median (w.valid j)

def raw (j : J) (i : s.Mark) : Can b R 16 (s.raw (w.valid j) i) := by
  rcases i with i|(_|⟨_ | _,k⟩)
  · exact (a.stored j).quantile (w.valid j)
      ((nat _ (i.isLt.le.trans a.fits.limits.1)).mul (read a.head.rad)) _ _
  · exact (a.med j).up (by decide)
  · exact ((a.med j).sub ((read a.head.near).mul ((one.add (read a.head.rad)).power
      (k.isLt.le.trans a.fits.limits.2)))).up (by decide)
  · exact ((a.med j).add ((read a.head.near).mul ((one.add (read a.head.rad)).power
      (k.isLt.le.trans a.fits.limits.2)))).up (by decide)

def left (j : J) (i : s.Mark) : Can b R 19 (w.piece s j i).a := by
  have t := a.raw j i
  exact ((zero.le t).conj (t.lt one)).test t zero

def right (j : J) (i : s.Mark) : Can b R 24 (w.piece s j i).b := by
  let g := fun k => if s.mark (w.valid j) i < s.mark (w.valid j) k then s.mark (w.valid j) k else 1
  have u (k) : Can b R 21 (g k) := ((a.left j i).lt (a.left j k)).test (a.left j k) one
  exact argmin a.fits.marks g u g u

def atTag (j : J) (e : s.Edge) (g : s.Mark → ℝ) (u : ∀ i, Can b R 24 (g i)) :
    Can b R 27 (g (w.tag s j e)) := by
  let f := fun i => if s.mark (w.valid j) i < w.v s j e then -s.mark (w.valid j) i else 2
  exact (strictWinner (k:=21) a.fits.marks f
    (fun i => ((a.left j i).lt (a.point j e)).test (a.left j i).neg two) g u
    s.orderedMarks s.markCount.le s.initialMark).up (by decide)

def ends (j : J) (e : s.Edge) :
    Can b R 27 (w.C s j e).a × Can b R 27 (w.C s j e).b :=
  ⟨a.atTag j e (fun i => (w.piece s j i).a) (fun i => (a.left j i).up (by decide)),
    a.atTag j e (fun i => (w.piece s j i).b) (a.right j)⟩

def power {x : ℝ} (v : Can b R 52 x) : Can b R 65 (pw (P.p-1) s.m x) :=
  powerEval (((read a.head.p).sub one).up (by decide)) v
    (by rw [a.head.order];exact a.fits.depth) a.fits.floor

def height (j : J) (e : s.Edge) : Can b R 67 (w.height s j e) :=
  ((a.power (((a.ends j e).2.sub (a.ends j e).1).up (by decide))).sub (read a.head.tol)).maximum zero

def mean (j : J) (e : s.Edge) : Can b R 68 (w.mean s j e) :=
  (((a.stored j).cdf (a.ends j e).2).sub ((a.stored j).cdf (a.ends j e).1)).mul (a.height j e)

def integral : Can b R 3 (flag (P.p-1 = (⌊P.p-1⌋₊:ℝ))) := by
  have r := (read (b:=b) a.head.p).sub one
  exact r.eq (r.floor (a.fits.floor.trans b.pow))

def scale (j : J) (i : s.Mark) : Can b R 66 (w.scale s j i) :=
  (a.integral.test half ((numeral 9 (by decide)).div (numeral 16 (by decide)))).mul
    (a.power ((((a.left j i).sub (a.med j)).maximum ((a.med j).sub (a.right j i))).up (by decide)))

end Frame
end FixedPoint.Tariff.Finite
