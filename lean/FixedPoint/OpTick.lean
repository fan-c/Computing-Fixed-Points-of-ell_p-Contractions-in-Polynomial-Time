import FixedPoint.OpService

noncomputable section
open Finset
namespace FixedPoint.Tariff.Signed

open One One.Paper Can
variable {J : Type} [Fintype J] [Nonempty J] {P : Input J} {b : Size} {R S : Ports}

variable {u : Review.Mode} {L : BasicLP} {w : J → Axis} {n : ℕ}

def singleRow (a : Header P R) (d : Axes b w R) (e : n ≤ b.H)
    (z : J → ℝ) (hz : ∀ j, z j ∈ₚ R)
    (x : ∀ j, physical w z j ∈ₚ R) (y : ∀ j, reply P u (physical w z) j ∈ₚ R) (j : J) :
    Can b R 16 (One.Paper.residual (transformed (feedback P u) w) ((plan P).time n) z j) := by
  have t : Can b R 5 ((plan P).time n) :=
    one.sub ((one.sub ((read a.step).div (two.mul (read a.dim)))).power e)
  have c := (d.axis j).atPoint (read (x j)) (physical_cube _ _ j)
  exact (t.mul ((c.add (response u a (y j))).div two)).sub (read (hz j))

variable [DecidableEq J]

def step (f : Fits b P) (a : Header P R) (d : Axes b w R)
    (hn : n < (plan P).K) (z : Slot (plan P) (transformed (feedback P u) w) n)
    (old : CloudData z.c R) :
    Run b (External P u L) R (b.H^34) (Fintype.card (Sign J × z.c.A)) 1
      (CloudData (tick _ _ hn z rfl (feedback P u).safe L).c) := by
  let o := transformed (feedback P u) w
  let r := One.pool (plan P).h z.c
  let v := fun i => One.Paper.residual o ((plan P).time (n+1)) (r i)
  let c := (plan P).prices z.c
  have hc := f.cols z
  have hp : ∃ μ : Law (Sign J × z.c.A), ∀ j, μ.avg (fun i => v i j) = 0 := by
    have h := (plan P).sufficient hn (feedback P u).safe
    obtain ⟨x,y,_⟩ := (plan P).advance n
    obtain ⟨m,hm⟩ := feasible o (plan P).step.1 z.c.μ z.c.z x y h z.balance
    exact ⟨joint m (fun _ => z.c.μ),fun j => (joint_avg _ _ _).trans (hm j)⟩
  have init : Block b R 22 (fun S => (∀ i j, r i j ∈ₚ S) × ∀ i, c i ∈ₚ S) :=
    (Block.all hc fun i => Block.all f.dim fun j => (shifted (b:=b) a old i j).save).pair
      (Block.all hc fun i => (price f a hn old i).save)
  refine Run.pad (Run.table init (n:=b.H^32) ?_) ?_
  case refine_2 => exact (Nat.le_succ _).trans ((b.join 22 32).trans (b.grow (by decide)))
  rintro S hs ⟨hr,hcst⟩
  have qs := collect (L:=L) (u:=u) f (a.mono hs) (d.mono hs) hc r hr
  refine Run.pad (qs.bind (d:=0) (e:=1) (c:=b.H^24) ?_) ?_
  case refine_2 => exact (Nat.le_succ _).trans ((b.join 30 24).trans (b.grow (by decide)))
  intro T st sam
  have rows : Block b T 21 (fun U => ∀ i j, v i j ∈ₚ U) :=
    Block.all hc fun i => Block.all f.dim fun j =>
      (singleRow (a.mono (hs.trans st)) (d.mono (hs.trans st)) (n:=n+1)
        (by have := f.limit;omega) (r i) (fun j => st (hr i j)) (sam.inputs i) (sam.replies i) j).save
  refine Run.pad (Run.table rows (n:=b.H^8) ?_) ?_
  case refine_2 => exact (Nat.le_succ _).trans ((b.join 21 8).trans (b.grow (by decide)))
  intro U tu hv
  let μ := (L.solve v c hp).val
  have fee := invoice_bound hc f.dim
  refine Run.pad (Run.call (A:=External P u L) (i:=0) (q:=0) (j:=1) (m:=0)
    (External.optimum v c hp hv (fun i => tu (st (hcst i)))) (n:=b.H^4) ?_) ?_
  case refine_2 => exact (Nat.add_le_add_right fee _).trans ((Nat.le_succ _).trans ((b.join 6 4).trans (b.grow (by decide))))
  intro V uv hw
  have keep : Block b V 4 (fun W => ∀ i, flag (0 < μ.w i) ∈ₚ W) :=
    Block.all hc fun i => (zero.lt (read (hw i))).save
  refine (Run.build keep).finish ?_
  intro W vw _
  change CloudData (compact (plan P).h z.c μ) W
  exact ⟨fun i => vw (hw i.val),fun i j => vw (uv (tu (st (hr i.val j))))⟩

def prefixCost (f : Fits b P) (a : Header P R) (d : Axes b w R) (hn : n ≤ (plan P).K) :
    let z := walk (plan P) (transformed (feedback P u) w) rfl (feedback P u).safe L n hn
    Run b (External P u L) R ((n+1)*b.H^34) z.queries n (CloudData z.c) := by
  induction n with
  | zero =>
    have k := (zero (b:=b) (R:=R)).save.pair one.save
    have z : Block b R 34 (CloudData (One.initial J)) :=
      (k.up (l:=34) (by decide)).weaken fun _ _ h => ⟨fun _ => h.2,fun _ _ => h.1⟩
    rw [zero_add,one_mul]
    exact Run.build z
  | succ n ih =>
    let z := walk (plan P) (transformed (feedback P u) w) rfl (feedback P u).safe L n (by omega)
    rw [Nat.succ_mul]
    exact (ih (by omega)).bind fun _ h data => step f (a.mono h) (d.mono h) hn z data

end FixedPoint.Tariff.Signed
