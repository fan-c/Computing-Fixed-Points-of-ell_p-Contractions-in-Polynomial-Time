import Machine.BitRefresh

noncomputable section
namespace FixedPoint.Bits

open Tariff
variable {b : Size} {D : Band b}

def width (b : Size) (s r : ℕ) : ℕ → ℕ
  | 0 => b.H^104 + s + 2
  | i+1 => (width b s r i)^(r+3)

theorem basis (b : Size) (s r i : ℕ) : b.H^104+s+2 ≤ width b s r i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [width]
    exact ih.trans (le_self_pow₀ (by omega) (by omega))

def scaleBand (b : Size) (s r : ℕ) : Band b where
  W := width b s r
  low := by
    have h := b.grow (by decide : 1 ≤ 104)
    rw [pow_one] at h
    rw [width];omega
  mono := monotone_nat_of_le_succ (fun i => by
    rw [width]
    have := basis b s r i
    exact le_self_pow₀ (by omega) (by omega))
  table := by
    intro i
    have := basis b s r i
    rw [width]
    refine le_trans ?_ (Nat.pow_le_pow_right (by omega : 0 < width b s r i)
      (by omega : 2+1 ≤ r+3))
    rw [pow_succ' (width b s r i) 2]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : b.H^104 + 1 ≤ width b s r i) 2)

theorem seed {s r : ℕ} : s ≤ (scaleBand b s r).W 0 := by
  change s ≤ b.H^104+s+2;omega

theorem setupBound {R : Ports} {P : Ports → Type} {k : ℕ} (a : Tariff.Block b R k P)
    (r : fits R (D.W 0)) (e : k ≤ 104) : Packed D 1 P := by
  intro T y
  exact batch a r D.low fun v =>
    ⟨y ⟨v.up ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ (b.grow e)) 2)).trans
      (D.table 0))⟩⟩

namespace Game
open RatGame RatGame.Design Tariff.Finite
variable {J : Type} [Fintype J] [Nonempty J] {P : Data J}

def size (P : Data J) := delta P * H P + inc P * H P

variable [DecidableEq J]
theorem reload {k n : ℕ} {z : Bank (scale P) n} (a : Ready z)
    (w : size P ≤ k) (j : J) :
    let p := z.axis j
    (∀ x ∈ p.marks, Short k x) ∧ (∀ i, Short k (p.edge i)) ∧ (∀ i, Short k (p.weight i)) := by
  intro p
  obtain ⟨D,C,h,d⟩ := a j
  have tick : P.rounds-n ≤ H P := (Nat.sub_le _ _).trans (Finite.fits P).ticks
  have u := Nat.mul_le_mul_left (delta P) tick
  have v := Nat.mul_le_mul_left (inc P) tick
  unfold size at w
  have den := d.trans (grow (show delta P * (P.rounds-n) ≤ k by omega))
  refine ⟨fun x e => (h.knots x e).short h.whole h.pos den (h.unit x e),fun i =>
    (h.edge i).short h.whole h.pos den ?_,fun i => ?_⟩
  · unfold Profile.edge;split
    · exact p.bounds _
    · exact ⟨zero_le_one,le_rfl⟩
  · have g := grow (show inc P*(P.rounds-n) ≤ k by omega)
    refine ⟨C,h.base,h.cp,h.weights _,h.scale.trans g,?_⟩
    rw [abs_of_pos (show 0 < C*p.weight i from h.active _)]
    exact (h.bound _).trans g

theorem restart {n : ℕ} {z : Bank (scale P) n} (a : Ready z)
    (w : size P ≤ D.W 1) (hd : Packed D 1 (Header (scale P)))
    (ok : Fits b (scale P)) : Packed D 1 (fun S => Finite.Frame b S (scale P) z.view) := by
  intro T y
  refine ⟨ok,(hd T y).some,fun j => ?_⟩
  obtain ⟨m,e,v⟩ := reload a w j
  have c := (z.size j).trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  exact ⟨by change (z.axis j).n ≤ _;have := ok.knots;have := (z.axis j).size;omega,
    fun x h => y ⟨m x h⟩,fun i => y ⟨e i⟩,fun i _ => y ⟨v i⟩⟩

end Game
end FixedPoint.Bits
