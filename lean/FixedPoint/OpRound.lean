import FixedPoint.OpTick
import FixedPoint.OpRefresh

noncomputable section
open Finset
namespace FixedPoint.Tariff.Signed

open One One.Paper Can
variable {J : Type} [Fintype J] [Nonempty J] {P : Input J} {b : Size} {R S : Ports}

variable [DecidableEq J] {u : Review.Mode} {L : BasicLP} {w : J → Axis} {Y : Feed P}

def discard (f : Fits b P) (a : Header P R)
    (h : CloudData (walkAt L Y w).c R) : Block b R 10 (CloudData (play L Y w).c) := by
  let z := walkAt L Y w
  let g := fun i => if (plan P).ζ ≤ z.c.μ.w i then z.c.μ.w i else 0
  have m := f.old z
  have k (i) : Can b R 2 (g i) :=
    ((read a.cut).le (read (h.masses i))).test (read (h.masses i)) zero
  have v := total m k
  have t := Block.all m fun i =>
    (((read (b:=b) a.cut).le (read (h.masses i))).save).pair (((k i).div v).save)
  have sc : (Fintype.card z.c.A:ℝ) ≤ (plan P).d+1 := by change _ ≤ (Fintype.card J:ℝ)+1;exact_mod_cast z.small
  have hz := (plan P).cutoff.1
  have hc := (mul_le_mul_of_nonneg_right sc hz.le).trans (plan P).cutoff.2.2
  let ν := (Machine.retain z.c.μ hz hc).val
  unfold play trim
  generalize (plan P).cutoff = bound
  rcases bound with ⟨_,_,_⟩
  change Block b R 10 (CloudData ⟨ν.Support,ν.onSupport,fun i => z.c.z i.val⟩)
  exact (t.up (l:=10) (by decide)).weaken fun _ s r =>
    ⟨fun i => (r i.val).2,fun i j => s (h.points i.val j)⟩

abbrev game (P : Input J) (u : Review.Mode) (L : BasicLP) (w : J → Axis) :=
  play L (feedback P u) w

structure Screen (P : Input J) (u : Review.Mode) (L : BasicLP) (w : J → Axis) (R : Ports) where
  points : ∀ i j, (game P u L w).x i j ∈ₚ R
  verdict : ∀ i, flag (check L (feedback P u) w i) ∈ₚ R
  some : flag (∃ i, check L (feedback P u) w i) ∈ₚ R

def screen (f : Fits b P) (a : Header P R)
    (s : Samples P u (game P u L w).x R) : Block b R 14 (Screen P u L w) := by
  have m := (game P u L w).small.trans (show Fintype.card J+1 ≤ b.H by have := f.axes;omega)
  have v (i) : Can b R 8 (flag (check L (feedback P u) w i)) := by
    have q := total (R:=R) (k:=5) (f:=fun j =>
      |(feedback P u).Y ((game P u L w).x i) j - (game P u L w).x i j|) f.dim fun j =>
      (((response u a (s.replies i j)).sub (read (s.inputs i j))).abs)
    exact q.le ((read a.stop).add (two.mul (tolerance u a)))
  have t := (Block.all m fun i => (v i).save).pair ((existsFlag m v).save)
  exact (t.up (l:=14) (by decide)).weaken fun _ sub r =>
    ⟨fun i j => sub (s.inputs i j),r.1,r.2⟩

def roundRun (f : Fits b P) (a : Header P R) (d : Axes b w R) :
    Run b (External P u L) R (b.H^38) (charge L (feedback P u) w) (plan P).K
      (Screen P u L w) := by
  have m := (game P u L w).small.trans (show Fintype.card J+1 ≤ b.H by have := f.axes;omega)
  have firstPart : Run b (External P u L) R (b.H^35) (walkAt L (feedback P u) w).queries
      (plan P).K (CloudData (walkAt L (feedback P u) w).c) := by
    apply Run.pad (prefixCost (n:=(plan P).K) f a d le_rfl)
    rw [show 35=34+1 from rfl,pow_succ' b.H 34]
    exact Nat.mul_le_mul_right _ f.limit
  refine Run.pad (firstPart.bind (c:=b.H^33) (e:=0) (d:=Fintype.card (game P u L w).c.A) ?_) ?_
  case refine_2 => exact (Nat.le_succ _).trans ((b.join 35 33).trans (b.grow (by decide)))
  intro S rs data
  refine Run.pad (Run.table (discard f (a.mono rs) data) (n:=b.H^31) ?_) ?_
  case refine_2 => exact (Nat.le_succ _).trans ((b.join 10 31).trans (b.grow (by decide)))
  intro T st rest
  have h : R ⊑ₚ T := fun x => st (rs x)
  have z := collect (u:=u) (L:=L) f (a.mono h) (d.mono h) m (game P u L w).c.z rest.points
  refine Run.pad (z.bind (c:=b.H^14) (d:=0) (e:=0) ?_) (le_trans (Nat.le_succ _) (b.join 30 14))
  intro U tu sam
  exact Run.build (screen f (a.mono (h.trans tu)) sam)

def returnPoint (f : Fits b P) (s : Screen P u L w R)
    (ok : ∃ i, check L (feedback P u) w i) :
    Block b R 5 (fun S => ∀ j, (game P u L w).x (Scan.first _ ok).val j ∈ₚ S) := by
  have m := (game P u L w).small.trans (show Fintype.card J+1 ≤ b.H by have := f.axes;omega)
  exact Block.all f.dim fun j => (Can.first ok m (fun i => read (s.verdict i))
    (fun i => (game P u L w).x i.val j) (fun i => read (s.points i.val j))).save

end FixedPoint.Tariff.Signed
