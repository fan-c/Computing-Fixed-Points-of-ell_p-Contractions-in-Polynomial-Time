import Machine.FnReadout

noncomputable section
namespace FixedPoint.Online.Proof.Rational
open Bits Cells Selection RatGame
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {b : Tariff.Size} {D : Band b} {x y r₀ : ℝ}

open Design
variable {D : ℕ} [NeZero D] {X : Data (Fin D)} {B : Band (Tariff.Finite.capacity X)}
  {b₀ : FixedPoint.State (Fin D)} {w₀ : View b₀} {d : Fin D} {t : (Design.scale X).Mark}
  {l : Hyp (Fin D)}

open Games
variable {q : View.Key (scale X) → ℝ} {e : (scale X).Edge}

def payAll := [set "norm" 0,times "u" (r "hyps") payCmd]
def allHyps (D : ℕ) := Fintype.card (Hyp (Fin D))
def unitAt (a : Point S) (l : Hyp (Fin D)) (j i : ℕ) := cube a "3/unit" (hypNum l) j i

theorem Readers (h : Budget p X B) (size : Rates X B w₀ q) (g : DotInput p X w₀ q d e a) :
    ∃ v, Front p payAll a v ∧ Reads X B w₀ q d e a (allHyps D) v ∧
      (num v "norm":ℝ) = Flip.norm (line X w₀ q d e) := by
  let z := a.set "norm" 0
  have init : Reads X B w₀ q d e a 0 z := by
    have low : 0 ≤ Flip.norm (line X w₀ q d e) := (abs_nonneg _).trans
      (Flip.component _ (Classical.ofNonempty (α:=Hyp (Fin D))))
    have val : (num z "norm":ℝ) = 0 := Rat.cast_zero
    exact ⟨(Same.refl _).set (by decide) _,by rw [val];exact Bits.zero.up (by omega),
      fun _ _ _ _ => rfl,by simp,by simp,by rw [val];exact low⟩
  have cnt : ⌊val z.mem (r "hyps")⌋₊ = allHyps D := by
    rw [reg,init.same.num _ (by decide),g.const.hyps,Nat.floor_natCast];rfl
  have fuel : allHyps D ≤ p.K := (Tariff.Finite.fits X).hyp.trans h.fuel
  have step i (lt : i<allHyps D) (v : Point S) (b : Reads X B w₀ q d e a i v) :
      ∃ u, Runs p payCmd (v.set "u" i) u ∧ Reads X B w₀ q d e a (i+1) u := by
    obtain ⟨l,rfl⟩ := hypAt (D:=D) lt
    exact payStep h size g l b
  obtain ⟨v,r,c⟩ := iterate (p:=p) (s:="u") (R:=Reads X B w₀ q d e a) cnt fuel init step
  exact ⟨v,.cons (.set rfl (fit_zero _)) (.cons r .nil),c,
    c.lower.antisymm (Finset.sup'_le _ _ (fun l _ => c.upper l (hypBound l)))⟩

def unitCmd := put₃ "unit" (r "u") (r "j") (r "e")
  (Finite.readout (r "u") (r "j") (r "e")/(r "norm"))
def unitNames := ["u","3/unit"]

structure Normal (X : Data (Fin D)) (w : View b₀) (q : View.Key (scale X) → ℝ)
    (d : Fin D) (e : (scale X).Edge) (a : Point S) (i : ℕ) (v : Point S) : Prop where
  same : Same a v unitNames
  outside : ∀ (l : Hyp (Fin D)) j k, j ≠ d.val ∨ k ≠ e.val → unitAt v l j k = unitAt a l j k
  done : ∀ l, hypNum l < i → (unitAt v l d.val e.val:ℝ) = Flip.unitVec (line X w q d e) l

theorem units (h : Budget p X B) (size : Rates X B w₀ q) (g : DotInput p X w₀ q d e a)
    (rd : ∀ l, (response a l d.val e.val:ℝ) = line X w₀ q d e l)
    (norm : (num a "norm":ℝ) = Flip.norm (line X w₀ q d e)) :
    ∃ v, Runs p (times "u" (r "hyps") unitCmd) a v ∧ Normal X w₀ q d e a (allHyps D) v := by
  have cnt : ⌊val a.mem (r "hyps")⌋₊ = allHyps D := by
    rw [reg,g.const.hyps,Nat.floor_natCast];rfl
  have fuel : allHyps D ≤ p.K := (Tariff.Finite.fits X).hyp.trans h.fuel
  have init : Normal X w₀ q d e a 0 a := ⟨.refl _,fun _ _ _ _ => rfl,by simp⟩
  apply iterate (R:=Normal X w₀ q d e a) cnt fuel init
  intro i lt u st
  obtain ⟨l,rfl⟩ := hypAt (D:=D) lt
  let z := u.set "u" (hypNum l)
  have f : Same a z unitNames := st.same.set (by decide) _
  have a₁ : ⌊val z.mem (r "u")⌋₊ = hypNum l := Nat.floor_natCast _
  have a₂ : ⌊val z.mem (r "j")⌋₊ = d.val := by rw [reg,f.num _ (by decide),g.axis,Nat.floor_natCast]
  have a₃ : ⌊val z.mem (r "e")⌋₊ = e.val := by rw [reg,f.num _ (by decide),g.edge,Nat.floor_natCast]
  let r₁ := val z.mem (Finite.readout (r "u") (r "j") (r "e")/(r "norm"))
  have eq : (r₁:ℝ) = Flip.unitVec (line X w₀ q d e) l := by
    change ((cube z "3/readout" ⌊val z.mem (r "u")⌋₊ ⌊val z.mem (r "j")⌋₊
      ⌊val z.mem (r "e")⌋₊ / num z "norm":ℚ):ℝ) = _
    rw [a₁,a₂,a₃,f.num _ (by decide),Rat.cast_div,norm]
    exact congrArg (·/_) ((congrArg Rat.cast (f.heap "3/readout" (by decide) _ _ _)).trans (rd l))
  let y := z.write ⟨"3/unit",hypNum l,d.val,e.val⟩ r₁
  have get (m : Hyp (Fin D)) (j k) : unitAt y m j k =
      if hypNum m=hypNum l ∧ j=d.val ∧ k=e.val then r₁ else unitAt u m j k := by
    unfold unitAt y;rw [cubeAfter];simp only [true_and];rfl
  refine ⟨y,.put a₁ a₂ a₃ rfl (store (h.cap (by decide)) (size.unit d e l) eq),
    writeCube f (by decide) _ _ _ _,?_,?_⟩
  · intro m j k diff
    rw [get,if_neg (fun x => diff.elim (· x.2.1) (· x.2.2)),st.outside _ _ _ diff]
  intro m hm;rw [get]
  split
  · next e => rw [hypInject e.1,eq]
  · next ne => exact st.done m (by simp at ne;omega)

end FixedPoint.Online.Proof.Rational
