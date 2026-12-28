import Machine.SimPowers

namespace FixedPoint.Online.Proof.Init
open Cells Bits.Signed
variable {S : Type} {p : Env S} {a : Point S} {n i : ℕ}

def saved (s : String) :=
  s ≠ "axis" ∧ s ≠ "1/m" ∧ s ≠ "1/Z" ∧ s ≠ "2/edge" ∧ s ≠ "2/u"

structure Fresh (b : Point S) (i : ℕ) : Prop where
  total : cell b "1/Z" i 0 = 1
  count : cell b "1/m" i 0 = 1
  left : cell b "2/edge" i 0 = 0
  right : cell b "2/edge" i 1 = 1
  height : cell b "2/u" i 0 = 1

theorem Fresh.axis (f : Fresh a i) : Walk.axisData a i 0 Raw.start := by
  refine ⟨by simp [f.total,Raw.start],1,by simp [f.count],by decide,by decide,
    by simp [f.left],by simp [f.right],?_,?_,?_,?_⟩
  · intro j h
    rw [show j=0 by omega]
    simp [f.left,f.right]
  · intro j h v;omega
  · intro j h
    rw [show j=0 by omega]
    exact ⟨0,le_rfl,by simp [f.height]⟩
  · intro x hx
    simp [f.left,f.right,f.height,Raw.start,One.Paper.Axis.start,
      min_eq_left hx.2,max_eq_right hx.1]

def fill (a : Point S) (i : ℕ) :=
  (((((a.set "axis" i).write ⟨"1/m",i,0,0⟩ 1).write ⟨"2/edge",i,0,0⟩ 0).write
    ⟨"2/edge",i,1,0⟩ 1).write ⟨"2/u",i,0,0⟩ 1).write ⟨"1/Z",i,0,0⟩ 1

def make := block [
  put "m" (r "axis") 1, put₂ "edge" (r "axis") 0 0, put₂ "edge" (r "axis") 1 1,
  put₂ "u" (r "axis") 0 1, put "Z" (r "axis") 1]

theorem filling (a : Point S) (i : ℕ) : Runs p make (a.set "axis" i) (fill a i) := by
  have h : ⌊(i:ℚ)⌋₊ = i := Nat.floor_natCast i
  refine .cons (.put ?_ rfl rfl rfl (fit_one _)) (.cons (.put ?_ rfl rfl rfl (fit_zero _))
    (.cons (.put ?_ rfl rfl rfl (fit_one _)) (.cons (.put ?_ rfl rfl rfl (fit_one _))
    (.cons (.put ?_ rfl rfl rfl (fit_one _)) .skip))))
  all_goals exact h

structure Seeded (a : Point S) (n : ℕ) (u : Point S) : Prop where
  axes : ∀ i, i < n → Fresh u i
  same : ∀ s, saved s → num u s = num a s

theorem beginAxes (dim : num a "d" = n) (room : n ≤ p.K) :
    ∃ u, Runs p startAxes a u ∧ Seeded a n u := by
  have count : ⌊val a.mem (r "d")⌋₊ = n := by rw [reg,dim,Nat.floor_natCast]
  refine iterate (R:=Seeded a) count room ⟨by simp,fun _ _ => rfl⟩ ?_
  intro i _ u v
  refine ⟨_,filling u i,?_,?_⟩
  · intro j hj
    by_cases h : j = i
    · subst j
      constructor <;> simp [fill,afterWrite]
    · have z := v.axes j (by omega)
      constructor <;> simp [fill,afterWrite,afterSet,h,z.total,z.left,z.right,z.height,z.count]
  intro s h
  simp [num,fill,afterWrite,afterSet,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2]
  exact v.same s h

end FixedPoint.Online.Proof.Init
