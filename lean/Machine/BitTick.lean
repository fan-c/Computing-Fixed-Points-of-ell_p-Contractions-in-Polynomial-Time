import Machine.BitMatrix

noncomputable section
open Finset
namespace FixedPoint.Tariff.Signed.Tape
open One One.Paper Can
open Bits (Band API Code Packed frame Short)
open Bits.Signed (Raw axes mode Stored spanBits pitch bump)
variable {J : Type} [Fintype J] [Nonempty J] {P : Input J} {b : Size} {D : Band b}
  {R S : Ports} {t n : ℕ} {u : Review.Mode} {w : J → Axis} {L : BasicLP}
  {a : J → Raw}

def collect {I : Type} [Fintype I] {k : ℕ} (f : Fits b P) (hdr : Header P R) (a : Axes b w R)
    (n : Fintype.card I ≤ b.H) (z : I → J → ℝ) (hz : ∀ i j, z i j ∈ₚ R) :
    Code b D (Services D P u L) R (b.H^30) (Fintype.card I) 0
      (Samples P u (fun i => physical w (z i))) k (k+2) := by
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
  refine Code.pad (Code.table table (n:=Fintype.card I*(Fintype.card J+1)+0) ?_) ?_
  · rintro S _ ⟨v,g⟩
    simpa only [Nat.add_zero] using
      (Code.call (D:=D) (i:=k+1) (t:=k+2) (j:=k+2) (n:=0) (q:=0) (m:=0) (b:=b) (A:=Services D P u L) (Q:=Samples P u x)
        (.query x (fun i => physical_cube w (z i)) g)
        (fun T sub r => Code.done fun _ h => ⟨fun i j => h (sub (v i j)),fun i j => h (r i j)⟩))
  · have e := Nat.mul_le_mul n (show Fintype.card J+1 ≤ b.H by have := f.axes;omega)
    rw [← sq] at e
    have := b.join 27 2
    have := b.grow (by decide : max 27 2+1 ≤ 30)
    omega


def zipCloud {c : Cloud J} : Bits.Zip (CloudData c) :=
  fun _ _ _ v w z => ⟨fun i => z (v.masses i) (w.masses i),fun i j => z (v.points i j) (w.points i j)⟩

variable [DecidableEq J]
def step (f : Fits b P) (wide : seedSize P ≤ D.W 0) (s : Stock P a t)
    (head : Packed D 1 (Header P)) (o₀ : Returned b P u) (basic : BasicSize D) (hdr : Header P R) (d : Axes b (mode a) R)
    (hn : n < (plan P).K) (z : Slot (plan P) (transformed (feedback P u) (mode a)) n)
    (old : CloudData z.c R) :
    Code b D (Services D P u L) R (b.H^34) (Fintype.card (Sign J × z.c.A)) 1
      (CloudData (tick _ _ hn z rfl (feedback P u).safe L).c) 6 6 := by
  let o := transformed (feedback P u) (mode a)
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
    (Block.all hc fun i => Block.all f.dim fun j => (shifted (b:=b) hdr old i j).save).pair
      (Block.all hc fun i => (price f hdr hn old i).save)
  have size : ∀ i j, Short (D.W 4) (v i j) := matrix f wide s head o₀ hn z
  have small : Packed D 6 (CloudData (tick _ _ hn z rfl (feedback P u).safe L).c) := by
    intro T y
    let μ := L.solve v c hp
    have bound := basic v μ.val hc f.dim μ.property.2.1 μ.property.1 size
    change Nonempty (CloudData (compact (plan P).h z.c μ.val) T)
    refine ⟨fun i => y ⟨(bound i.val).up (D.mono (by decide))⟩,fun i j => y ⟨?_⟩⟩
    let next := tick _ _ hn z rfl (feedback P u).safe L
    have r := (next.radius i).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hn) (plan P).step.1.le)
    exact (length (next.grid i) r j).up (wide.trans (D.mono (by decide)))
  refine Code.reset (j:=12) ?_ (by decide) small zipCloud
  refine Code.pad (Code.table init (n:=b.H^32) ?_) ?_
  case refine_2 => exact (Nat.le_succ _).trans ((b.join 22 32).trans (b.grow (by decide)))
  rintro S hs ⟨hr,hcst⟩
  have qs := collect (D:=D) (k:=7) (L:=L) (u:=u) f (hdr.mono hs) (d.mono hs) hc r hr
  refine Code.pad (qs.bind (d:=0) (e:=1) (c:=b.H^24) ?_) ?_
  case refine_2 => exact (Nat.le_succ _).trans ((b.join 30 24).trans (b.grow (by decide)))
  intro T st sam
  have rows : Block b T 21 (fun U => ∀ i j, v i j ∈ₚ U) :=
    Block.all hc fun i => Block.all f.dim fun j =>
      (singleRow (hdr.mono (hs.trans st)) (d.mono (hs.trans st)) (n:=n+1)
        (by have := f.limit;omega) (r i) (fun j => st (hr i j)) (sam.inputs i) (sam.replies i) j).save
  refine Code.pad (Code.table rows (n:=b.H^8) ?_) ?_
  case refine_2 => exact (Nat.le_succ _).trans ((b.join 21 8).trans (b.grow (by decide)))
  intro U tu hv
  let μ := (L.solve v c hp).val
  have fee := invoice_bound hc f.dim
  refine Code.pad (Code.call (A:=Services D P u L) (u:=0) (q:=0) (v:=1) (m:=0) (t:=11)
    (Services.optimum v c hp hv (fun i => tu (st (hcst i))) hc f.dim size) (n:=b.H^4) ?_) ?_
  case refine_2 => exact (Nat.add_le_add_right fee _).trans ((Nat.le_succ _).trans ((b.join 6 4).trans (b.grow (by decide))))
  intro V uv hw
  have keep : Block b V 4 (fun W => ∀ i, flag (0 < μ.w i) ∈ₚ W) :=
    Block.all hc fun i => (zero.lt (read (hw i))).save
  refine (Code.build keep).finish ?_ (fun _ _ h q => q.mono h)
  intro W vw _
  change CloudData (compact (plan P).h z.c μ) W
  exact ⟨fun i => vw (hw i.val),fun i j => vw (uv (tu (st (hr i.val j))))⟩

def prefixCost (f : Fits b P) (wide : seedSize P ≤ D.W 0) (s : Stock P a t)
    (head : Packed D 1 (Header P)) (o₀ : Returned b P u) (basic : BasicSize D) (hdr : Header P R) (d : Axes b (mode a) R) (hn : n ≤ (plan P).K) :
    let z := walk (plan P) (transformed (feedback P u) (mode a)) rfl (feedback P u).safe L n hn
    Code b D (Services D P u L) R ((n+1)*b.H^34) z.queries n (CloudData z.c) 6 6 := by
  induction n with
  | zero =>
    have k := (zero (b:=b) (R:=R)).save.pair one.save
    have z : Block b R 34 (CloudData (One.initial J)) :=
      (k.up (l:=34) (by decide)).weaken fun _ _ h => ⟨fun _ => h.2,fun _ _ => h.1⟩
    rw [zero_add,one_mul]
    refine (Code.build z).reset (by decide) ?_ zipCloud
    exact fun _ y => ⟨fun _ => y ⟨Bits.one.up (Nat.zero_le _)⟩,
      fun _ _ => y ⟨Bits.zero.up (Nat.zero_le _)⟩⟩
  | succ n ih =>
    let z := walk (plan P) (transformed (feedback P u) (mode a)) rfl (feedback P u).safe L n (by omega)
    rw [Nat.succ_mul]
    exact (ih (by omega)).bind fun _ h data => step f wide s head o₀ basic (hdr.mono h) (d.mono h) hn z data

def roundRun (f : Fits b P) (wide : seedSize P ≤ D.W 0) (s : Stock P a t)
    (head : Packed D 1 (Header P)) (o₀ : Returned b P u) (basic : BasicSize D) (hdr : Header P R) (d : Axes b (mode a) R) :
    Code b D (Services D P u L) R (b.H^38) (charge L (feedback P u) (mode a)) (plan P).K
      (Screen P u L (mode a)) 6 10 := by
  have m := (game P u L (mode a)).small.trans (show Fintype.card J+1 ≤ b.H by have := f.axes;omega)
  have firstPart : Code b D (Services D P u L) R (b.H^35) (walkAt L (feedback P u) (mode a)).queries
      (plan P).K (CloudData (walkAt L (feedback P u) (mode a)).c) 6 6 := by
    apply Code.pad (prefixCost (n:=(plan P).K) f wide s head o₀ basic hdr d le_rfl)
    rw [show 35=34+1 from rfl,pow_succ' b.H 34]
    exact Nat.mul_le_mul_right _ f.limit
  refine Code.pad (firstPart.bind (c:=b.H^33) (e:=0) (d:=Fintype.card (game P u L (mode a)).c.A) ?_) ?_
  case refine_2 => exact (Nat.le_succ _).trans ((b.join 35 33).trans (b.grow (by decide)))
  intro S rs data
  refine Code.pad (Code.table (discard f (hdr.mono rs) data) (n:=b.H^31) ?_) ?_
  case refine_2 => exact (Nat.le_succ _).trans ((b.join 10 31).trans (b.grow (by decide)))
  intro T st rest
  have h : R ⊑ₚ T := fun x => st (rs x)
  have z := collect (D:=D) (k:=7) (u:=u) (L:=L) f (hdr.mono h) (d.mono h) m (game P u L (mode a)).c.z rest.points
  refine Code.pad (z.bind (c:=b.H^14) (d:=0) (e:=0) ?_) (le_trans (Nat.le_succ _) (b.join 30 14))
  intro U tu sam
  exact Code.build (screen f (hdr.mono (h.trans tu)) sam)


end FixedPoint.Tariff.Signed.Tape
