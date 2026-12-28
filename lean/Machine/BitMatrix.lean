import Machine.BitAxes

noncomputable section
open Finset
namespace FixedPoint.Tariff.Signed.Tape
open One One.Paper Can
open Bits (Band API Code Packed frame Short)
open Bits.Signed (Raw axes mode Stored spanBits pitch bump)
variable {J : Type} [Fintype J] [Nonempty J] {P : Input J} {b : Size} {D : Band b}
  {R S : Ports} {t n : ℕ} {u : Review.Mode} {w : J → Axis} {L : BasicLP}
  {a : J → Raw}


/-- The Cramer bound on a basic solution involves the equality matrix
and the unit normalization, independently of the objective. -/
def BasicSize (D : Band b) :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (v : I → J → ℝ) (μ : Law I),
    Fintype.card I ≤ b.H → Fintype.card J ≤ b.H → μ.Basic v →
    (∀ j, μ.avg (fun i => v i j) = 0) → (∀ i j, Short (D.W 4) (v i j)) →
    ∀ i, Short (D.W 5) (μ.w i)

def Returned (b : Size) (P : Input J) (u : Review.Mode) :=
  ∀ x, InCube x → ∀ j, Short b.H (reply P u x j)

theorem rounded (f : Fits b P) (copy : Bool) : Returned b P (.grid copy) := by
  intro x hx j
  let y := if copy then snap (plan P).bits x else x
  have c : InCube y := by unfold y;split;exact snap_cube hx _;exact hx
  have r := Grid.spec (plan P).bits (P.cube y c j)
  exact (Bits.dyadic r.1 r.2.2).up (Nat.le_of_succ_le f.precision)

inductive Services (D : Band b) (P : Input J) (u : Review.Mode) (L : BasicLP) : API
  | query {R : Ports} {I : Type} [Fintype I] {k : ℕ} (x : I → J → ℝ)
      (cube : ∀ i, InCube (x i)) (given : ∀ i j, sent P u (x i) j ∈ₚ R) :
      Services D P u L k (k+1) R (fun S => ∀ i j, reply P u (x i) j ∈ₚ S)
        (Fintype.card I*(Fintype.card J+1)) (Fintype.card I) 0
  | optimum {R : Ports} {I : Type} [Fintype I] (v : I → J → ℝ) (c : I → ℝ)
      (h : ∃ μ : Law I, ∀ j, μ.avg (fun i => v i j) = 0)
      (rows : ∀ i j, v i j ∈ₚ R) (cost : ∀ i, c i ∈ₚ R)
      (cols : Fintype.card I ≤ b.H) (dim : Fintype.card J ≤ b.H)
      (narrow : ∀ i j, Short (D.W 4) (v i j)) :
      Services D P u L 10 11 R (fun S => ∀ i, (L.solve v c h).val.w i ∈ₚ S)
        (invoice (Fintype.card I) (Fintype.card J)) 0 1

theorem meets (h : BasicSize D) (o : Returned b P u) : Bits.Meets D (Services D P u L) := by
  intro k l R p n q m t _ T y
  cases t with
  | query x hx _ => exact ⟨fun i j => y ⟨(o _ (hx i) j).up (D.base _)⟩⟩
  | optimum v c f _ _ a d s =>
    let z := L.solve v c f
    exact ⟨fun i => y ⟨(h v z.val a d z.property.2.1 z.property.1 s i).up
      (D.mono (by decide : 5 ≤ 11))⟩⟩

theorem length {x : J → ℝ} (h : (plan P).lattice x)
    (d : dist₁ x 0 ≤ (plan P).K*(plan P).h) (j : J) : Short (seedSize P) (x j) := by
  have g : |x j| ≤ (plan P).K*(plan P).h := by
    apply le_trans _ d
    simpa [dist₁] using single_le_sum (s:=univ) (f:=fun j => |x j|)
      (fun i _ => abs_nonneg _) (mem_univ j)
  have p := Bits.Signed.pitch_pos P
  refine ⟨pitch P,Bits.intN _,p,?_,(Bits.bitNat _).trans (Bits.grow (by unfold seedSize;omega)),?_⟩
  · obtain ⟨i,e⟩ := h j
    unfold Bits.On;rw [e,mul_left_comm,Bits.Signed.pitch_eq,mul_one];exact ⟨i,rfl⟩
  · rw [abs_mul,abs_of_pos p]
    refine le_trans (mul_le_mul_of_nonneg_left g p.le) ?_
    rw [mul_left_comm,Bits.Signed.pitch_eq,mul_one]
    exact (Bits.bitNat _).trans (Bits.grow (by unfold seedSize;omega))

theorem Stock.chart (s : Stock P a t) (f : Fits b P) (wide : seedSize P ≤ D.W 0) :
    Packed D 2 (Axes b (mode a)) := by
  have v := (s.current f wide _ Widen.id).some
  intro T y
  exact Bits.batch (buildMode f s v) (Bits.bounded _) (D.base _) fun z =>
    ⟨y ⟨z.up ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ
      (b.grow (by decide : 16 ≤ 104))) 2)).trans (D.table 1))⟩⟩

variable [DecidableEq J]
theorem matrix (f : Fits b P) (wide : seedSize P ≤ D.W 0)
    (s : Stock P a t) (head : Packed D 1 (Header P)) (o : Returned b P u)
    (hn : n < (plan P).K) (z : Slot (plan P) (transformed (feedback P u) (mode a)) n)
    (i : Sign J × z.c.A) (j : J) :
    Short (D.W 4) (One.Paper.residual (transformed (feedback P u) (mode a))
      ((plan P).time (n+1)) (One.pool (plan P).h z.c i) j) := by
  let x := One.pool (plan P).h z.c i
  have hx : (plan P).lattice x := (plan P).moved_lattice (z.grid i.2) i.1
  have ex : dist₁ x 0 ≤ (plan P).K*(plan P).h := by
    refine (triangle _ (z.c.z i.2) _).trans ?_
    rw [show x = One.pool _ z.c i from rfl,One.pool,moved (plan P).step.1]
    have r := mul_le_mul_of_nonneg_right (show (n:ℝ)+1 ≤ (plan P).K by exact_mod_cast hn)
      (plan P).step.1.le
    linarith [z.radius i.2]
  have loc (k) : Short (D.W 3) (physical (mode a) x k) := by
    obtain ⟨E,d,p,r,v⟩ := Bits.Signed.enlarged (s.short k) s.live.time
    have m := Nat.mul_le_mul_right (bump P) s.live.time
    exact ((v _ hx).short d p r (physical_cube _ _ _)).up
      (m.trans ((show spanBits P ≤ D.W 0 by unfold seedSize at wide;omega).trans
        (D.mono (by decide))))
  have g := singleRow (R:=frame (D.W 3)) (b:=b) (u:=u) (n:=n+1)
    (head _ (Bits.includeIn (D.mono (by decide : 1 ≤ 3)))).some
    (s.chart f wide _ (Bits.includeIn (D.mono (by decide : 2 ≤ 3)))).some
    (by have := f.limit;omega) x
    (fun k => ⟨(length hx ex k).up (wide.trans (D.mono (by decide)))⟩)
    (fun k => ⟨loc k⟩) (fun k => ⟨(o _ (physical_cube _ _) k).up (D.base _)⟩) j
  exact (Bits.scalar g (Bits.bounded _) (D.base _)).up
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ
      (b.grow (by decide : 16 ≤ 104))) 2)).trans (D.table 3))

end FixedPoint.Tariff.Signed.Tape
