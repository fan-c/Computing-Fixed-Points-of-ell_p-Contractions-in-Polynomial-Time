import Machine.NumSearch

noncomputable section
namespace FixedPoint.Online.Proof
open Bits

theorem enlarge {b : Tariff.Size} (D : Band b) (i : ℕ) :
    b.H*(64*D.W i+64)+64*D.W i+64 ≤ D.W (i+1) := by
  have ample := b.ample
  have pos : 1 ≤ D.W i := by have := D.base i;omega
  have h : b.H ≤ b.H^104 := by simpa using b.grow (by decide : 1 ≤ 104)
  have y : 128*(b.H+1) ≤ (b.H^104+1)^2 :=
    (show 128*(b.H+1) ≤ (b.H+1)^2 by nlinarith).trans (Nat.pow_le_pow_left (by omega) _)
  have z := Nat.mul_le_mul_left (D.W i) y
  exact le_trans (by nlinarith [Nat.mul_le_mul_left b.H pos] :
    b.H*(64*D.W i+64)+64*D.W i+64 ≤ D.W i*((b.H^104+1)^2)) (D.table i)

namespace Walk
open One One.Paper Bits.Signed Tariff.Signed.Tape Cells Selection
variable {S : Type} {p : Env S} [NeZero p.x.d] {P : One.Input (Fin p.x.d)}
  {w : Fin p.x.d → Raw} {a v : Point S} {t level : ℕ}

def headKeys := ["d","eps","steps","gamma","h","q","factor","cutoff","B","grid","snap",
  "limit","1/Z","1/m","2/edge","2/u"]

theorem Header.carry (h : Header p P t w a)
    (e : ∀ s ∈ headKeys, ∀ i j, cell v s i j = cell a s i j) : Header p P t w v := by
  have f (s : String) (ok : s ∈ headKeys) : num v s = num a s := e s ok 0 0
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [f _ (by decide),h.dim]
  · rw [f _ (by decide),h.accuracy]
  · rw [f _ (by decide),h.steps]
  · rw [f _ (by decide),h.gamma]
  · rw [f _ (by decide),h.spacing]
  · rw [f _ (by decide),h.ratio]
  · rw [f _ (by decide),h.factor]
  · rw [f _ (by decide),h.cutoff]
  · rw [f _ (by decide),h.digits]
  · rw [f _ (by decide),h.grid]
  · rw [f _ (by decide),h.mode]
  · rw [f _ (by decide),h.limit]
  intro j
  unfold axisData
  simp only [e "2/edge" (by decide),e "2/u" (by decide),e "1/Z" (by decide),e "1/m" (by decide)]
  exact h.axes j

theorem Header.frame {keys : List String} (h : Header p P t w a) (s : Same a v keys)
    (clean : ∀ k ∈ headKeys, k ∉ keys) : Header p P t w v :=
  h.carry (fun k hk => s.cell k (clean _ hk))

theorem StoredAxes.head (h : StoredAxes p P t w a) : Header p P t w a := by
  obtain ⟨u,z,f⟩ := h
  apply z.carry
  intro k hk
  have ok : Protected k := by
    simp only [headKeys,List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Protected]
  exact f _ ok

theorem Header.stored (h : Header p P t w a) : StoredAxes p P t w a :=
  ⟨a,h,FrameEq.refl _⟩

abbrev scaleD (p : Env S) [NeZero p.x.d] (P : One.Input (Fin p.x.d)) (r : ℕ) :=
  Bits.EndOne.band P (digits p.x) r

theorem Fits.high (h : Fits (p:=p) P level) {k : ℕ} (hk : k ≤ 32) :
    (scaleD p P level).W k ≤ p.W :=
  ((scaleD p P level).mono hk).trans ((le_max_right _ _).trans h.2)

theorem Fits.limits (h : Fits (p:=p) P level) :
    (Tariff.Signed.capacity P).H ≤ p.K ∧ (Tariff.Signed.capacity P).H ≤ p.W :=
  ⟨(messages _).1.trans ((le_max_left _ _).trans h.1),
    ((scaleD p P level).base _).trans (h.high le_rfl)⟩

theorem Fits.dims (h : Fits (p:=p) P level) :
    p.x.d+1 ≤ p.K ∧ p.x.d+1 ≤ p.W := by
  have g := (Tariff.Signed.fits P).axes
  rw [Fintype.card_fin] at g
  exact ⟨(covers h).1,le_trans (by omega) h.limits.2⟩

theorem seedBound (p : Env S) [NeZero p.x.d] (P : One.Input (Fin p.x.d)) (r : ℕ) :
    seedSize P ≤ (scaleD p P r).W 0 := (Nat.le_add_left _ (digits p.x)).trans Bits.seed

theorem locationBound {z : Fin p.x.d → ℝ} (s : Stock P w t) (lat : (plan P).lattice z)
    (j : Fin p.x.d) :
    Short (spanBits P) (One.Paper.physical (mode w) z j) := by
  obtain ⟨_,d,q,r,v⟩ := Bits.Signed.enlarged (s.short j) s.live.time
  exact ((v _ lat).short d q r (physical_cube _ _ _)).up
    (Nat.mul_le_mul_right (bump P) s.live.time)

theorem clipBound {z : Fin p.x.d → ℝ} (lat : (plan P).lattice z) (j : Fin p.x.d) :
    Short (pitch P) (One.clip z j) :=
  (Bits.Signed.lattice _ lat j).short (intN _) (pitch_pos P) (bitNat _) (clipped _ _)

theorem biasBound (s : Stock P w t) (j : Fin p.x.d) : Short (rounds P+3) (w j).s := by
  have bounded := (s.total j).2.trans (Bits.grow s.live.time.le)
  have z := (w j).bounds
  have whole : Whole (2*(w j).s) := by
    unfold Raw.s
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact intN _
  refine ⟨2,int2,by norm_num,whole,?_,?_⟩
  · exact le_trans (by norm_num : (2:ℝ) ≤ 2^(1:ℕ)) (Bits.grow (by omega))
  rw [abs_of_nonneg (by linarith [(w j).pos] : 0 ≤ 2*(w j).s),pow_add]
  linarith [(w j).pos]

end Walk
end FixedPoint.Online.Proof
