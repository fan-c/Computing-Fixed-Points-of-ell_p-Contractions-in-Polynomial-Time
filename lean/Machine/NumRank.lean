import Machine.NumWindow

noncomputable section
namespace FixedPoint.Online.Proof.Walk
open One One.Paper Bits.Signed Tariff.Signed.Tape Cells Selection Bits 
variable {S : Type} {p : Env S} [NeZero p.x.d] {P : One.Input (Fin p.x.d)}
  {w : Fin p.x.d → Raw} {a v : Point S} {t level : ℕ}

structure Chart (a : Point S) (j t : ℕ) (u : Raw) (m : ℕ) (c : Slices.Curve m) : Prop where
  reads : Slices.Reads a j c
  scale : (cell a "1/Z" j 0:ℝ) = u.Z
  len : m ≤ 1+2*t
  marks : ∀ i, 0 < i → i < m → c.e i ∈ u.p.marks
  ht : ∀ i, i < m → ∃ k : ℕ, k ≤ t ∧ c.u i = 2^k
  mass : ∀ x ∈ Set.Icc (0:ℝ) 1, c.area x = u.Z*u.p.F x

omit [NeZero p.x.d] in
theorem chart {j : ℕ} {u : Raw} (g : axisData a j t u) :
    ∃ m, ∃ c : Slices.Curve m, Chart a j t u m c := by
  obtain ⟨z,m,len,_,top,first,last,step,marks,ht,area⟩ := g
  let c : Slices.Curve m := ⟨fun i => (cell a "2/edge" j i:ℝ),fun i => (cell a "2/u" j i:ℝ),
    first,last,step,by
      intro i hi
      obtain ⟨k,_,e⟩ := ht i hi
      rw [e];positivity⟩
  exact ⟨m,c,⟨len,fun _ _ => rfl,fun _ _ => rfl⟩,z,top,marks,ht,area⟩

variable {j : Fin p.x.d} {z : Fin p.x.d → ℝ} {m : ℕ} {c : Slices.Curve m}
theorem Chart.width (g : Chart a j t (w j) m c) (s : Stock P w t) :
    Slices.Width c (spanBits P + rounds P) := by
  constructor
  · intro i hi
    obtain ⟨E,v,d⟩ := s.short j
    have on : On E (c.e i) := by
      rcases eq_or_lt_of_le hi with rfl|h
      · rw [c.last];exact int1.on v.whole
      rcases Nat.eq_zero_or_pos i with rfl|hi
      · rw [c.first];exact int0.on v.whole
      exact v.marks _ (g.marks _ hi h)
    exact (on.short v.whole v.pos d (c.inside hi)).up
      ((Nat.mul_le_mul_right (bump P) s.live.time.le).trans (Nat.le_add_right _ _))
  intro i hi
  obtain ⟨k,h,e⟩ := g.ht _ hi
  rw [e]
  refine shortInt (int2.pow _) ?_
  rw [abs_of_pos (by positivity)]
  exact Bits.grow ((h.trans s.live.time.le).trans (Nat.le_add_left _ _))

def rankCode := invert (r "j") (r "logical") (ceilE (2*total (r "j"))/2)

theorem invertRank (size : Fits (p:=p) P level) (s : Stock P w t)
    (head : Header p P t w a) (lat : (plan P).lattice z)
    (axis : num a "j" = j.val) (prob : (num a "logical":ℝ) = One.clip z j) :
    ∃ y, Runs p rankCode a y ∧ Same a y Slices.scratch ∧
      (num y "inv":ℝ) = physical (mode w) z j := by
  obtain ⟨n,d,g⟩ := chart (head.axes j)
  let x := physical (mode w) z j
  let b := (w j).s
  let D := scaleD p P level
  let L := Tariff.Signed.capacity P
  have cap : n ≤ L.H := by
    have bound := (Tariff.Signed.fits P).outer
    have len := g.len
    have time := s.live.time
    unfold L;omega
  have sw : seedSize P ≤ D.W 0 := seedBound _ _ _
  unfold seedSize at sw
  have loc : x ∈ Set.Icc (0:ℝ) 1 := physical_cube _ _ _
  have exactRank : d.cdf b x = One.clip z j * ((w j).Z+b) := by
    have e := (w j).equation x
    rw [show (w j).proxy.rank x = One.clip z j from rank_exact _ _ _] at e
    rw [Slices.Curve.cdf,g.mass _ loc]
    unfold b
    linear_combination -e
  have bp : Short (D.W 0+3) b := (biasBound s j).up (by omega)
  have g1 := enlarge D 0
  norm_num only [Nat.zero_add] at g1
  have h01 : D.W 0 ≤ D.W 1 := D.mono (by decide)
  have tgt : Short (D.W 1) (d.cdf b x) := by
    rw [exactRank]
    exact ((clipBound lat j).mul ((s.total j).1.add bp)).up (by omega)
  have wide : Slices.room n (D.W 1) ≤ p.W := by
    refine le_trans ?_ ((enlarge D 1).trans (size.high (by decide)))
    unfold Slices.room
    have f := Nat.mul_le_mul cap (show 3*D.W 1+2 ≤ 64*D.W 1+64 by omega)
    unfold L at f
    omega
  have ready : Slices.Ready p a j (D.W 1) d b x :=
    ⟨g.reads,⟨fun i hi => ((g.width s).edges _ hi).up (by omega),
      fun i hi => ((g.width s).heights _ hi).up (by omega)⟩,bp.up (by omega),
      (w j).pos.le.trans (w j).bounds.1,tgt,(locationBound s lat j).up (by omega),loc,wide⟩
  unfold rankCode
  refine Slices.run ready ?_ (j.isLt.le.trans (Nat.le_of_succ_le size.dims.2)) ?_ ?_ ?_
  · exact axis
  · change (((⌈2*cell a "1/Z" ⌊num a "j"⌋₊ 0⌉₊:ℚ)/2:ℚ):ℝ) = _
    rw [axis,Nat.floor_natCast]
    have ceil (q : ℚ) : ⌈q⌉₊ = ⌈(q:ℝ)⌉₊ := TM.roundQ_cast true q
    rw [ceil,Rat.cast_mul,Rat.cast_ofNat,g.scale,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat]
    rfl
  · intro q _
    change (num a "logical":ℝ)*_ = _
    rw [prob,g.scale,exactRank]
  · exact cap.trans size.limits.1

end FixedPoint.Online.Proof.Walk
