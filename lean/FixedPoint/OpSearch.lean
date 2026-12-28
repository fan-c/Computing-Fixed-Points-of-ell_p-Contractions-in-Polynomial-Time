import FixedPoint.OpVertex

noncomputable section
open Finset
namespace FixedPoint.Tariff.Finite

open RatGame RatGame.View Can
variable {J : Type} [Fintype J] [Nonempty J] {P : Data J} {s : Scale (P.p-1) P.z}
  {b : Size} {R U : Ports}

open Draft (Shape Span mix seek)
omit [Nonempty J]

/-- On the full dyadic interval the midpoint is always interior.
The integer offsets are loop counters. No scan ranges over the sites. -/
def search {r z : ℝ} (u : Shape r z) (depth : u.bits ≤ b.H)
    (f : ℕ → ℝ) (paid : ∀ i, Can b R 42 (f i)) (l : 0 < f 0) (h : f u.N ≤ 0)
    (use : ℕ → ℝ → ℝ)
    (build : ∀ i t, Can b R 44 t → Can b R 47 (use i t)) :
    Can b R 49 (use (u.bracket f l h).val.i (u.bracket f l h).val.t) := by
  let k := fun i => Scalar.reg (f i)
  let g := fun i => f i/(f i-f (i+1))
  have visit (n i j : ℕ) (hj : j=i+2^n) :
      Steps b R (use (seek k n i j).val (g (seek k n i j).val)) (b.H^47+n*(b.H^43+1)) := by
    induction n generalizing i j with
    | zero =>
      rw [seek,zero_mul,add_zero]
      exact build i _ ((paid i).div ((paid i).sub (paid (i+1))))
    | succ n ih =>
      rw [pow_succ] at hj
      have t : i+2^n < j := by have := Nat.two_pow_pos n;omega
      rw [seek,Nat.succ_mul]
      dsimp only [Scalar.branch,k,Scalar.reg]
      rw [if_pos t]
      refine Steps.pad (Steps.branch (n:=b.H^47+n*(b.H^43+1)) ((paid (i+2^n)).le zero) ?_ ?_) ?_
      · intro yes
        rw [if_pos yes]
        exact ih i (i+2^n) rfl
      · intro no
        rw [if_neg no]
        exact ih (i+2^n) j (by omega)
      · change b.H^43 + _ + 1 ≤ _
        omega
  exact Steps.pad (visit u.bits 0 u.N (by rw [zero_add];rfl)) (scan_bound b depth 43 47)

namespace Local
variable {C : Span} (a : Local b R s C)
include a

def encode (x : ℝ) (e : C.mem x) (v : Can b R 16 x)
    (use : ℕ → ℝ → ℝ)
    (build : ∀ i t, Can b R 44 t → Can b R 47 (use i t)) :
    Can b R 50 (use (s.shape.encodeI C x e).val.i (s.shape.encodeI C x e).val.t) := by
  apply (v.le a.left).choose (l:=49)
  · intro h;unfold Shape.encodeI;rw [dif_pos h];exact (build _ _ (zero.up (by decide))).up (by decide)
  intro h
  unfold Shape.encodeI
  rw [dif_neg h]
  exact search _ (Nat.le_of_succ_le a.f.search) (fun i => x-s.shape.nodeI C i)
    (fun i => (v.sub (a.node i)).up (by decide))
    (by dsimp only;rw [(s.shape.stepsI C).2.2.1];linarith)
    (by dsimp only;rw [(s.shape.stepsI C).2.2.2];linarith [e.2]) use build

def answer (q : s.shape.Key → ℝ) (hq : ∀ i, q i ∈ₚ R)
    (use : ℕ → ℝ → ℝ)
    (build : ∀ i t, Can b R 44 t → Can b R 47 (use i t)) :
    Can b R 51 (use (s.shape.respondI C q).val.i (s.shape.respondI C q).val.t) := by
  let f := fun i => Shape.dot (s.shape.φ₀I C i) q
  have price (i) : Can b R 42 (f i) :=
    total a.f.basis (fun j => (a.entry i j).mul (read (hq j)))
  unfold Shape.respondI
  generalize s.shape.cornersI C = z
  rcases z with ⟨_,_,_,_⟩
  dsimp only
  apply ((price 0).le zero).choose (l:=50)
  · intro h;rw [dif_pos h];exact (build _ _ (zero.up (by decide))).up (by decide)
  intro h
  rw [dif_neg h]
  apply (zero.le (price s.shape.N)).choose (l:=49)
  · intro v;rw [dif_pos v];exact (build _ _ (one.up (by decide))).up (by decide)
  intro v
  rw [dif_neg v]
  exact search _ (Nat.le_of_succ_le a.f.search) f price (lt_of_not_ge h) (le_of_not_ge v) use build

def physical (i : ℕ) (t : ℝ) (e : Can b R 44 t) :
    Can b R 47 (mix t (s.shape.nodeI C i) (s.shape.nodeI C (i+1))) :=
  ((one.sub e).mul (a.node i)).add (e.mul (a.node (i+1)))

def feature (j : s.shape.Key) (i : ℕ) (t : ℝ) (e : Can b R 44 t) :
    Can b R 47 (mix t (s.shape.φ₀I C i j) (s.shape.φ₀I C (i+1) j)) :=
  ((one.sub e).mul (a.entry i j)).add (e.mul (a.entry (i+1) j))

end Local

def Frame.feature {d : State J} {w : View d} (a : Frame b R s w) (j : J) (e : s.Edge)
    (i : s.shape.Key) : Can b R 51 (w.φ s j e i) := by
  have g : Local b R s (w.C s j e) := ⟨a.fits,a.head,(a.ends j e).1,(a.ends j e).2⟩
  exact (g.encode _ _ (a.point j e) _ (g.feature i)).up (by decide)

end FixedPoint.Tariff.Finite
