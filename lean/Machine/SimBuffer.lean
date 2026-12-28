import Machine.SimSparse

noncomputable section
namespace FixedPoint.Online.Proof.Walk
open One One.Paper Bits.Signed Tariff.Signed.Tape CloudStep
variable {S : Type} {p : Env S} [NeZero p.x.d] {r : ℕ}
  {P : One.Input (Fin p.x.d)} {n t : ℕ} {w : Fin p.x.d → Raw}

theorem integer_position {x : Fin p.x.d → ℝ} {q : ℚ} {j : Fin p.x.d}
    (lat : (plan P).lattice x) (radius : dist₁ x 0 ≤ (plan P).K*(plan P).h)
    (write : (q:ℝ)*(plan P).h = x j) (size : (plan P).K ≤ p.W) :
    bitsOK p.W q := by
  have pos := (plan P).step.1
  obtain ⟨i,e⟩ := lat j
  have eq := mul_right_cancel₀ pos.ne' (write.trans e)
  apply fits (n:=(plan P).K) _ size
  apply Bits.shortInt ⟨i,eq⟩
  apply le_trans _ (Bits.bitNat _)
  apply le_of_mul_le_mul_right _ pos
  rw [← abs_of_pos pos,← abs_mul,write,abs_of_pos pos]
  apply le_trans _ radius
  simpa [dist₁] using Finset.single_le_sum (s:=Finset.univ) (f:=fun j => |x j|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ j)

def Positioned (s : Layer (p:=p) P w n) (perm : Order (p:=p) s) (a : Point S) :=
  ∀ i j, (Cells.cand a i.val j.val:ℝ) * (plan P).h =
    One.pool (plan P).h s.c (perm i) j

theorem buffer {a : Point S}
    (h : Fits (p:=p) P r) (he : (p.x.eps:ℝ) = P.ε)
    (stock : Stock P w t) (hn : n < (plan P).K)
    (s : Layer (p:=p) P w n) {perm : Order (p:=p) s}
    (sized : Cells.num a "d" = p.x.d) (cnt : Cells.num a "col" = Fintype.card (CloudStep.Atoms s))
    (entries : Positioned (p:=p) s perm a) {μ : Law (CloudStep.Atoms s)}
    (reply : Solution a.mem.reply perm (matrix s) ((plan P).prices s.c) μ) :
    Cells.Buffer p a (plan P).h perm μ (One.pool (plan P).h s.c) := by
  let b := Tariff.Signed.capacity P
  let D := Bits.EndOne.band P (digits p.x) r
  have f := Tariff.Signed.fits P
  have num : Fintype.card (CloudStep.Atoms s) ≤ b.H := by
    change Fintype.card (Sign (Fin p.x.d) × s.c.A) ≤ b.H
    rw [Fintype.card_prod,show Fintype.card (Sign (Fin p.x.d)) =
      2*Fintype.card (Fin p.x.d) by simp [Sign,mul_comm]]
    exact (Nat.mul_le_mul_left _ s.small).trans f.pool
  have d : p.x.d ≤ b.H := by
    have l := f.axes
    rw [Fintype.card_fin] at l
    unfold b;omega
  have wide : seedSize P ≤ D.W 0 := (Nat.le_add_left _ (digits p.x)).trans Bits.seed
  have eps := (repr_size p.x).2
  rw [he] at eps
  have y := eps.up (show digits p.x ≤ D.W 0 from (Nat.le_add_right _ _).trans Bits.seed)
  have i : Bits.fits (Tariff.Ports.one P.ε) (D.W 0) := fun v => v.down.symm ▸ y
  have head := Bits.setupBound (D:=D) (Tariff.Signed.setup f (R:=Tariff.Ports.one P.ε) ⟨rfl⟩)
    i (by decide)
  have m := Tariff.Signed.Tape.matrix f wide stock head (rounded f p.x.snap) hn s
  have hi : b.H ≤ p.K := (messages b).1.trans ((le_max_left _ _).trans h.1)
  have top : D.W 32 ≤ p.W := (le_max_right _ _).trans h.2
  have useW := (D.base 32).trans top
  have fitsMass := Bits.cramer_size b (Bits.EndOne.size P (digits p.x)) r
    (matrix s) μ num (by simpa using d) reply.basic reply.balance m
  refine ⟨sized,cnt,num.trans hi,num.trans useW,d.trans hi,reply.mass,?_,entries,?_⟩
  · intro k
    refine fits (n:=D.W 5) ?_ ((D.mono (by decide)).trans top)
    unfold Cells.load
    rw [reply.mass]
    exact fitsMass _
  intro k j hj
  let x := One.pool (plan P).h s.c (perm k)
  have lat : (plan P).lattice x :=
    (plan P).moved_lattice (s.grid (perm k).2) (perm k).1
  have radius : dist₁ x 0 ≤ (plan P).K*(plan P).h := by
    refine (triangle _ (s.c.z (perm k).2) _).trans ?_
    rw [show x = One.pool _ s.c _ from rfl,One.pool,moved (plan P).step.1]
    have z := mul_le_mul_of_nonneg_right
      (show (n:ℝ)+1 ≤ (plan P).K by exact_mod_cast hn) (plan P).step.1.le
    linarith [s.radius (perm k).2]
  exact integer_position (p:=p) lat radius (entries k ⟨j,hj⟩)
    ((Nat.le_of_succ_le f.limit).trans useW)

end FixedPoint.Online.Proof.Walk
