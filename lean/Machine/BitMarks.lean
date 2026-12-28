import Machine.BitQuantiles

noncomputable section
open Finset
namespace FixedPoint.Bits.Game
open RatGame RatGame.Design Tariff.Finite
variable {J : Type} [Fintype J] [Nonempty J] (P : Data J)
  {b : State J} {D C : ℝ} {w : ℕ}

def H := (capacity P).H
def geom := (2:ℝ)^P.Mbits * (R P:ℝ)^H P
def base := 2*((scale P).N:ℝ)*geom P
def charge := 1+H P+(H P+H P*H P)

theorem rb : R P ≤ H P := by
  have u := (fits P).limits.1
  change ⌈1/(1/(R P:ℝ))⌉₊ ≤ _ at u
  simpa only [one_div,inv_inv,Nat.ceil_natCast] using u

theorem base_scale :
    Whole (base P) ∧ 0 < base P ∧ base P ≤ (2:ℝ)^charge P := by
  have a := (scale P).pos
  have r := Rpos P
  refine ⟨(int2.mul (intN _)).mul ((int2.pow _).mul ((intN _).pow _)),
    by unfold base geom;positivity,?_⟩
  have f := fits P
  have e : (↑(scale P).N:ℝ) ≤ 2^H P := (bitNat _).trans (grow (Nat.le_of_succ_le f.edges))
  have u : (R P:ℝ) ≤ 2^H P := (bitNat _).trans (grow (rb P))
  have v : (2:ℝ)^P.Mbits ≤ 2^H P := grow (by unfold H;have := f.depth;omega)
  unfold base geom charge
  rw [pow_add,pow_add,pow_one,pow_add,pow_mul]
  gcongr

theorem base_geom {k : ℕ} (hk : k ≤ H P) :
    On (base P) ((scale P).t*(1+(scale P).ρ)^k) := by
  have y : On ((R P:ℝ)^k) ((1+(scale P).ρ)^k) := by
    unfold On
    rw [← mul_pow]
    apply Whole.pow
    change Whole ((R P:ℝ)*(1+1/(R P:ℝ)))
    rw [mul_add,mul_one,mul_div_cancel₀ _ (Rpos P).ne']
    exact (intN _).add int1
  have z : On ((2:ℝ)^P.Mbits) (scale P).t := by
    change Whole ((2:ℝ)^P.Mbits*(1/2)^P.Mbits)
    rw [← mul_pow];norm_num;exact int1
  have a := (z.mul y).extend ((intN (R P)).pow (H P-k))
  rw [mul_assoc,← pow_add,Nat.add_sub_of_le hk] at a
  unfold base
  rw [mul_comm]
  exact a.extend (int2.mul (intN _))

theorem base_median : On (base P) (1/2) := by
  unfold base On
  rw [mul_assoc 2 (↑(scale P).N:ℝ) (geom P), mul_right_comm, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),one_mul]
  exact (intN _).mul ((int2.pow _).mul ((intN _).pow _))

theorem base_fine (i : ℕ) : On (base P) (i/((scale P).N:ℝ)) := by
  unfold On base
  rw [mul_right_comm, mul_assoc 2, mul_div_cancel₀ _ (by exact_mod_cast (scale P).pos.ne')]
  exact (int2.mul (intN _)).mul ((int2.pow _).mul ((intN _).pow _))

theorem base_coarse (i : ℕ) : On (base P) (i*(scale P).ρ) := by
  have e : (↑(scale P).N:ℝ)*(i*(scale P).ρ) = (L P:ℝ)*i := by
    change (↑(L P*R P:ℕ):ℝ)*(i*(1/(R P:ℝ))) = _
    rw [Nat.cast_mul]
    field_simp [(Rpos P).ne']
  unfold base On
  rw [mul_right_comm,mul_assoc 2,e]
  exact (int2.mul ((intN _).mul (intN _))).mul ((int2.pow _).mul ((intN _).pow _))

def extend (p : Profile) (D C : ℝ) := D * base P * massKeys p C

variable {j : J} {p : Profile}

theorem mark (g : Sheet p D C w) (m : p.Models b j) (i : (scale P).Mark) :
    On (extend P p D C) ((scale P).mark m i) := by
  have u := (base_scale P).1
  have x := g.inverse m u m.median.property.1 (m.median.property.2.symm ▸ base_median P)
  have offset (k : Fin (Draft.layers (scale P).t (scale P).ρ+1)) :
      On (extend P p D C) ((scale P).t*(1+(scale P).ρ)^k.val) := by
    unfold extend
    rw [mul_comm D]
    exact ((base_geom P (k.isLt.le.trans (fits P).limits.2)).extend g.whole).extend g.product.1
  unfold Scale.mark
  dsimp only;split
  · rcases i with i|(_|⟨_|_,k⟩)
    · simp only [Scale.raw]
      apply g.inverse m u (Profile.Models.quantile ..).property.1
      rw [(Profile.Models.quantile ..).property.2]
      exact base_coarse P _
    · exact x
    · exact x.sub (offset k)
    · exact x.add (offset k)
  · exact int0.on ((g.whole.mul u).mul g.product.1)

theorem keys {a : View b} (g : Sheet (a.axis j) D C w) {x : ℝ}
    (hx : x ∈ a.keys (scale P) j) :
    On (extend P (a.axis j) D C) x ∧ x ∈ Set.Icc (0:ℝ) 1 := by
  let s := scale P
  let m := a.valid j
  have u := (base_scale P).1
  have v := (g.whole.mul u).mul g.product.1
  have f (i : s.Mark) : On (extend P (a.axis j) D C) (s.next m i) := by
    unfold Scale.next;dsimp only;split
    · exact mark P g m _
    · exact int1.on v
  simp only [View.keys,mem_insert,mem_union,mem_image,mem_univ,true_and] at hx
  rcases hx with rfl|⟨e,rfl⟩|⟨e,rfl⟩|⟨e,rfl⟩
  · exact ⟨g.inverse m u m.median.property.1 (m.median.property.2.symm ▸ base_median P),
      m.median.property.1⟩
  · have r := (m.edgeAt s.pos e.val (Nat.le_of_lt_succ e.isLt)).property
    exact ⟨g.inverse m u r.1 (r.2.symm ▸ base_fine P _),r.1⟩
  · exact ⟨mark P g m (a.tag s j e),(a.C s j e).lo,(a.C s j e).lt.le.trans (a.C s j e).hi⟩
  · exact ⟨f (a.tag s j e),(a.C s j e).lo.trans (a.C s j e).lt.le,(a.C s j e).hi⟩

end FixedPoint.Bits.Game
