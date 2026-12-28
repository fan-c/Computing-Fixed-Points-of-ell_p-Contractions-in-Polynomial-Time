import FixedPoint.OpPrices

noncomputable section
open Finset
namespace FixedPoint.Tariff.Signed

open One One.Paper Can
variable {J : Type} [Fintype J] [Nonempty J] {P : Input J} {b : Size} {R S : Ports}

/-- The mode is public. Only grid mode requests a dyadic reply.
Multiplication by the discount is done by the caller. -/
def sent (P : Input J) (u : Review.Mode) (x : J → ℝ) :=
  if (match u with | .exact => false | .grid t => t) then One.Paper.snap (plan P).bits x else x

abbrev feedback (P : Input J) (u : Review.Mode) := Review.signedFeed P u

def reply (P : Input J) (u : Review.Mode) : (J → ℝ) → J → ℝ :=
  match u with
  | .exact => P.F
  | .grid t => (device P t).O

def response (u : Review.Mode) (a : Header P R) {x : J → ℝ} {j : J}
    (y : reply P u x j ∈ₚ R) :
    Can b R 2 ((feedback P u).Y x j) := by
  cases u <;> exact (one.sub (read a.scale)).mul (read y)

def tolerance (u : Review.Mode) (a : Header P R) : Can b R 0 (feedback P u).e := by
  cases u
  · exact zero
  · exact read a.tol

def invoice (m d : ℕ) := (m+1)*Cost.matrix m (Simplex.rows m d) + 8*(m+1)

theorem invoice_bound {m d : ℕ} (hm : m ≤ b.H) (hd : d ≤ b.H) :
    invoice m d ≤ b.H^6 := by
  have z : m+1 ≤ 2*b.H := by have := b.pos;omega
  have r : Simplex.rows m d+1 ≤ 6*b.H := by unfold Simplex.rows;have := b.pos;omega
  have a := Nat.mul_le_mul z (Nat.mul_le_mul (Nat.mul_le_mul_left 16 z) r)
  have t := Nat.mul_le_mul_left 8 z
  have v : b.H ≤ b.H^3 := by simpa using b.grow (by decide : 1 ≤ 3)
  have e := b.pad 3
  have f := b.pad 4
  have g := b.pad 5
  unfold invoice Cost.matrix
  ring_nf at a t ⊢
  norm_num at e f g
  omega

/-- A vector of query calls or one basic LP. The LP count in this
relation counts basic solves. The accompanying bill expands the sweep. -/
inductive External (P : Input J) (u : Review.Mode) (L : BasicLP) : Service
  | query {R : Ports} {I : Type} [Fintype I] (x : I → J → ℝ)
      (cube : ∀ i, InCube (x i)) (given : ∀ i j, sent P u (x i) j ∈ₚ R) :
      External P u L R (fun S => ∀ i j, reply P u (x i) j ∈ₚ S)
        (Fintype.card I*(Fintype.card J+1)) (Fintype.card I) 0
  | optimum {R : Ports} {I : Type} [Fintype I] (v : I → J → ℝ) (c : I → ℝ)
      (h : ∃ μ : Law I, ∀ j, μ.avg (fun i => v i j) = 0)
      (rows : ∀ i j, v i j ∈ₚ R) (cost : ∀ i, c i ∈ₚ R) :
      External P u L R (fun S => ∀ i, (L.solve v c h).val.w i ∈ₚ S)
        (invoice (Fintype.card I) (Fintype.card J)) 0 1

variable {u : Review.Mode} {L : BasicLP} {w : J → Axis} {I : Type} [Fintype I]

structure Axes (b : Size) (w : J → Axis) (R : Ports) where
  axis : ∀ j, AxisData b R (w j)
  marks : ∀ j x, x ∈ (w j).marks → x ∈ₚ R

omit [Fintype J] [Nonempty J] in
def Axes.mono (a : Axes b w R) (h : R ⊑ₚ S) : Axes b w S :=
  ⟨fun j => ⟨(a.axis j).short,fun i => h ((a.axis j).atEdge i),
    fun i => h ((a.axis j).atRank i)⟩,fun j x m => h (a.marks j x m)⟩

structure Samples (P : Input J) (u : Review.Mode) (x : I → J → ℝ) (S : Ports) where
  inputs : ∀ i j, x i j ∈ₚ S
  replies : ∀ i j, reply P u (x i) j ∈ₚ S

def collect (f : Fits b P) (hdr : Header P R) (a : Axes b w R)
    (n : Fintype.card I ≤ b.H) (z : I → J → ℝ) (hz : ∀ i j, z i j ∈ₚ R) :
    Run b (External P u L) R (b.H^30) (Fintype.card I) 0
      (Samples P u (fun i => physical w (z i))) := by
  let x := fun i => physical w (z i)
  have val (i j) : Can b R 11 (x i j) :=
    (a.axis j).inverse ((zero.maximum (one.minimum (read (hz i j)))).up (by decide)) (clipped _ j)
  have t (i j) : Can b R 21 (sent P u (x i) j) := by
    cases u with
    | exact => exact (val i j).up (by decide)
    | grid t =>
      cases t
      · exact (val i j).up (by decide)
      · exact (val i j).snap (physical_cube _ _ _) (by have := f.precision;omega) (read hdr.bits)
  have table : Block b R 27 (fun S => (∀ i j, x i j ∈ₚ S) × ∀ i j, sent P u (x i) j ∈ₚ S) :=
    (Block.all n fun i => Block.all f.dim fun j => (val i j).save).pair
      (Block.all n fun i => Block.all f.dim fun j => (t i j).save)
  refine Run.pad (Run.table table (n:=Fintype.card I*(Fintype.card J+1)+0) ?_) ?_
  · rintro S _ ⟨v,g⟩
    simpa only [Nat.add_zero] using
      (Run.call (b:=b) (A:=External P u L) (Q:=Samples P u x)
        (.query x (fun i => physical_cube w (z i)) g)
        (fun T sub r => Run.done ⟨fun i j => sub (v i j),r⟩))
  · have e := Nat.mul_le_mul n (show Fintype.card J+1 ≤ b.H by have := f.axes;omega)
    rw [← sq] at e
    have := b.join 27 2
    have := b.grow (by decide : max 27 2+1 ≤ 30)
    omega

end FixedPoint.Tariff.Signed
