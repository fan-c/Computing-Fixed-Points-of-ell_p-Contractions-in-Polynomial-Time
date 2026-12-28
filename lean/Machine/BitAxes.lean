import Machine.BitController

noncomputable section
open Finset
namespace FixedPoint.Tariff.Signed.Tape
open One One.Paper Can
open Bits (Band API Code Packed frame Short)
open Bits.Signed (Raw axes mode Stored spanBits pitch bump)
variable {J : Type} [Fintype J] [Nonempty J] {P : Input J} {b : Size} {D : Band b}
  {R S : Ports} {t n : ℕ} {u : Review.Mode} {w : J → Axis} {L : BasicLP}
  {a : J → Raw}

structure Stock (P : Input J) (a : J → Raw) (t : ℕ) : Prop where
  live : Live P (axes a) t
  short : ∀ j, Stored P (a j) t
  inside : ∀ j x, x ∈ (a j).p.marks → x ∈ Set.Icc (0:ℝ) 1

structure State (b : Size) (a : J → Raw) (R : Ports) where
  trueAxes : Axes b (axes a) R
  total : ∀ j, (a j).Z ∈ₚ R

def seedSize (P : Input J) :=
  2*(spanBits P + rounds P) + pitch P + (plan P).K

theorem Stock.total (h : Stock P a t) (j : J) :
    Short (spanBits P + rounds P) (a j).Z ∧ (a j).Z ≤ (2:ℝ)^t := by
  obtain ⟨E,v,d⟩ := h.short j
  have high := d.trans (Bits.grow (Nat.mul_le_mul_right (bump P) h.live.time.le))
  have e := v.area 1 Bits.int1 1 (Bits.int1.on (v.whole.mul Bits.int1))
  rw [mul_one,(a j).p.one,mul_one] at e
  refine ⟨⟨E,v.whole,v.pos,e,high.trans (Bits.grow (Nat.le_add_right _ _)),?_⟩,v.high⟩
  rw [abs_of_pos (mul_pos v.pos (a j).pos),pow_add]
  exact mul_le_mul high (v.high.trans (Bits.grow h.live.time.le)) (a j).pos.le (by positivity)

theorem Stock.current (h : Stock P a t) (f : Fits b P) (wide : seedSize P ≤ D.W 0) :
    Packed D 1 (State b a) := by
  intro T y
  have g := wide.trans (D.mono (by decide : 0 ≤ 1))
  unfold seedSize at g
  have m (j x) (hx : x ∈ (a j).p.marks) : Short (D.W 1) x := by
    obtain ⟨E,v,d⟩ := h.short j
    exact ((v.marks _ hx).short v.whole v.pos d (h.inside _ _ hx)).up
      ((Nat.mul_le_mul_right (bump P) h.live.time.le).trans (by unfold spanBits at *;omega))
  refine ⟨⟨fun j => ?_,fun j x hx => y ⟨m _ _ hx⟩⟩,fun j => y ⟨(h.total j).1.up (by omega)⟩⟩
  apply Classical.choice
  obtain ⟨E,v,d⟩ := h.short j
  let p := (a j).p
  have high : E ≤ 2^spanBits P := d.trans (Bits.grow (Nat.mul_le_mul_right (bump P) h.live.time.le))
  have edge (i : ℕ) : Bits.On E (p.mesh.edge i) ∧ p.mesh.edge i ∈ Set.Icc (0:ℝ) 1 := by
    unfold Profile.edge
    split
    · rename_i e
      let k : Fin p.mesh.keys.card := ⟨i,e⟩
      have q : p.mesh.node k ∈ p.mesh.keys := (p.mesh.keys.orderIsoOfFin rfl k).property
      refine ⟨?_,p.mesh.bounds k⟩
      change Bits.On E (p.mesh.node k)
      simp only [Profile.keys,mem_insert,mem_filter] at q
      rcases q with q|q|q
      · rw [q];exact Bits.int0.on v.whole
      · rw [q];exact Bits.int1.on v.whole
      · exact v.marks _ q.1
    · exact ⟨Bits.int1.on v.whole,zero_le_one,le_rfl⟩
  refine ⟨?_,fun i => y ⟨((edge i).1.short v.whole v.pos high (edge i).2).up (by omega)⟩,
    fun i => y ⟨?_⟩⟩
  · exact ((axes a j).mesh.last.le.trans (keyCount _)).trans
      (by change (axes a j).marks.card+2 ≤ _;have := h.live.size j;have := h.live.time;have := f.outer;omega)
  · let x := p.mesh.edge i
    have c : p.F x ∈ Set.Icc (0:ℝ) 1 :=
      ⟨p.zero.symm.trans_le (p.mono (edge i).2.1),(p.mono (edge i).2.2).trans_eq p.one⟩
    have s := v.area 1 Bits.int1 x (by rw [mul_one];exact (edge i).1)
    rw [mul_one] at s
    have z := (h.total j).1
    have r : Short (spanBits P + rounds P) ((a j).Z*p.F x) := by
      refine ⟨E,v.whole,v.pos,s,high.trans (Bits.grow (by omega)),?_⟩
      rw [abs_of_nonneg (mul_nonneg v.pos.le (mul_nonneg (a j).pos.le c.1)),pow_add]
      exact mul_le_mul high ((mul_le_of_le_one_right (a j).pos.le c.2).trans
        (v.high.trans (Bits.grow h.live.time.le))) (mul_nonneg (a j).pos.le c.1) (by positivity)
    have e := r.div z
    rw [mul_div_cancel_left₀ _ (a j).pos.ne'] at e
    exact e.up (by omega)

def buildMode (f : Fits b P) (h : Stock P a t) (w : State b a R) :
    Block b R 16 (Axes b (mode a)) := by
  have p (j) (i) : Can b R 10 ((mode a j).F ((mode a j).mesh.edge i)) := by
    let u := w.trueAxes.axis j
    have z := read (b:=b) (w.total j)
    have ceilBound : ⌈2*(a j).Z⌉₊ ≤ 2^b.H := by
      apply Nat.ceil_le.mpr;push_cast
      refine le_trans (mul_le_mul_of_nonneg_left (h.total j).2 (by norm_num : (0:ℝ) ≤ 2)) ?_
      rw [← pow_succ'];exact Bits.grow (by have := h.live.time;have := f.outer;omega)
    have s := ((two.mul z).ceil ceilBound).div two
    exact (((((s.sub z).mul (u.edge i)).add
      ((two.mul z).mul (read (u.atRank i)))).div (s.add z))).up (by decide)
  have r (j) : Fintype.card (Fin (mode a j).mesh.keys.card) ≤ b.H := by
    rw [Fintype.card_fin]
    exact (keyCount _).trans (by
      change (axes a j).marks.card+2 ≤ _
      have := h.live.size j;have := h.live.time;have := f.outer;omega)
  have chart := Block.all f.dim fun j => Block.all (r j) fun i => (p j i.val).save
  refine ((chart.pair (one (b:=b) (R:=R)).save).up (l:=16) (by decide)).weaken ?_
  rintro S sub ⟨v,e⟩
  refine ⟨fun j => ⟨(w.trueAxes.axis j).short,fun i => sub ((w.trueAxes.axis j).atEdge i),?_⟩,
    fun j x hx => sub (w.trueAxes.marks j x hx)⟩
  intro i
  by_cases l : i < (mode a j).mesh.keys.card
  · exact v j ⟨i,l⟩
  · rwa [Profile.edge,dif_neg l,(mode a j).one]

end FixedPoint.Tariff.Signed.Tape
