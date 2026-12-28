import Machine.FnSlide

noncomputable section
namespace FixedPoint.Online.Proof.Rational
open Bits Cells Selection RatGame
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {b : Tariff.Size} {D : Band b} {x y r₀ : ℝ}


open Slices
variable {c : Curve m} {names : List String}

theorem splice (data : Slices.Reads a j c) (axis : num a "ja" = j) (pos : num a "pos" = (i+1:ℕ))
    (cut : (num a "cut":ℝ) = x) (small : Short w x)
    (hi : i < m) (l : c.e i < x) (rgt : x < c.e (i+1))
    (width : Width c w) (room : w ≤ p.W) (size : m+1 ≤ p.W) (fuel : m ≤ p.K) :
    ∃ y, Runs p splitCode a y ∧ Wall a y j insertKeys ∧ Slices.Reads y j (refineAt c i x hi l rgt) := by
  obtain ⟨v,go,z⟩ := openSpace data axis pos hi width room (Nat.le_of_succ_le size) fuel
  let b := v.write ⟨"2/edge",j,i+1,0⟩ (num a "cut")
  let y := b.write ⟨"1/m",j,0,0⟩ (m+1:ℕ)
  have ix := (z.frame.same.num "ja" (by decide)).trans axis
  have writeEdge : Runs p (put₂ "edge" (r "ja") (r "pos") (r "cut")) v b := by
    refine Runs.put ?_ ?_ rfl (z.frame.same.num _ (by decide)) (fits (cut.symm ▸ small) room)
    · rw [reg,ix,Nat.floor_natCast]
    · rw [reg,z.frame.same.num _ (by decide),pos,Nat.floor_natCast]
  have incM : Runs p (put "m" (r "ja") (r "top"+1)) b y := by
    refine Runs.put ?_ rfl rfl ?_ (fit_nat (p:=p) size)
    · change ⌊num v "ja"⌋₊ = _
      rw [ix,Nat.floor_natCast]
    change num v "top"+1 = _
    rw [z.top,Nat.cast_succ]
  refine ⟨y,(go.append (.cons writeEdge (.cons incM .nil))).blockRun,
    ((z.frame.more (by decide)).write (s:="2/edge") (by decide) _ _).write
      (by decide) _ _,⟨by simp [y,afterWrite],?_,?_⟩⟩
  · intro t ht
    change (cell y "2/edge" j t:ℝ) = newEdge c i x t
    simp only [y,b,afterWrite]
    by_cases e : t = i+1
    · subst t;simp [newEdge,cut]
    simp only [e,and_false,if_false]
    have val : (cell v "2/edge" j t:ℝ) = newEdge c i x t := by
      unfold newEdge
      split
      · exact z.edge _ (by omega)
      have old := z.pushed (t-1) (by omega) (by omega)
      rwa [Nat.sub_add_cancel (by omega)] at old
    simpa using val
  intro t ht
  change (cell y "2/u" j t:ℝ) = c.u (source i t)
  unfold source
  have val : (cell v "2/u" j t:ℝ) = c.u (if t ≤ i then t else t-1) := by
    split
    · exact z.height _ (by omega) (by omega)
    have old := z.raised (t-1) (by omega) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at old
  simpa [y,b,afterWrite] using val

theorem newTotal (g : Slices.Reads a j c) (width : Width c w) (axis : num a "j" = j)
    (fuel : m ≤ p.K) (cap : Slices.room m w ≤ p.W) (index : j ≤ p.W) :
    ∃ v, Runs p (recount (r "j")) a v ∧ Wall a v j sumKeys ∧
      Slices.Reads v j c ∧ (cell v "1/Z" j 0:ℝ) = c.area 1 := by
  obtain ⟨b,run,f,area,ok⟩ := areaRun (e:=1) (x:=1) g width axis
    (by change ((1:ℚ):ℝ) = 1;norm_num) (Bits.one.up (Nat.zero_le _)) fuel cap index
  let v := b.write ⟨"1/Z",j,0,0⟩ (num b "area")
  have putZ : Runs p (put "Z" (r "j") (r "area")) b v := by
    refine Runs.put ?_ rfl rfl rfl ok
    rw [reg,f.num _ (by decide),axis,Nat.floor_natCast]
  have fr : Wall a v j sumKeys :=
    ((Wall.fromSame f (by decide)).more (by decide)).write (by decide) _ _
  refine ⟨v,run.cons (.cons putZ .skip),fr,⟨(fr.same.cell "1/m" (by decide) _ _).trans g.len,?_,?_⟩,?_⟩
  · intro i hi;rw [fr.same.cell _ (by decide),g.edge _ hi]
  · intro i hi;rw [fr.same.cell _ (by decide),g.ht _ hi]
  · simp [v,afterWrite,area]

end FixedPoint.Online.Proof.Rational
