import Machine.FnSelected

noncomputable section
namespace FixedPoint.Online.Proof.Rational
open Bits Cells Selection RatGame
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {b : Tariff.Size} {D : Band b} {x y r₀ : ℝ}

open Design
variable [NeZero p.x.d] {P : Problem (Fin p.x.d)} {level : ℕ}
  {z : Bank (Design.scale (rounded P p.x.snap)) (n+1)}

open Games Dialog
variable {ms : List (boxGame p P level z).M}
  {q : View.Key (scale (rounded P p.x.snap)) → ℝ}
  {χ : Interior (scale (rounded P p.x.snap)) → Bool}

open Check Finset
variable {c₀ : (boxGame p P level z).Cert} {l : Hyp (Fin p.x.d)}

variable {r₀' : List ℚ} {i₀ : View.Coord (scale (rounded P p.x.snap))}

set_option maxHeartbeats 2000000 in
theorem groupRun (h : Budget p (rounded P p.x.snap) (boardWidth p P level))
    (g : Report p P level z ms r₀' c₀ a) (lab : num a "u" = hypNum l) :
    ∃ v, Front p startTotals a v ∧ Same a v totalNames ∧ (num v "prob":ℝ) = groupMass ms r₀' l ∧
      (num v "worst":ℝ) = initialPay ms r₀' l := by
  let B := boardWidth p P level
  let f := massAt ms r₀' l
  let k := fun i => f i*rowFee ms i
  let R := fun j (u : Point S) => Same a u totalNames ∧ (num u "prob":ℝ) = partialSum Fin.val f j ∧
    (num u "worst":ℝ) = partialSum Fin.val k j
  let b := (a.set "prob" 0).set "worst" 0
  have z₀ : R 0 b := by
    refine ⟨((Same.refl _).set (by decide) _).set (by decide) _,?_,?_⟩ <;>
      rw [partialFirst] <;> exact Rat.cast_zero
  have count : ⌊val b.mem (r "numOuter")⌋₊ = ms.length := by
    rw [reg,z₀.1.num _ (by decide),g.book.count,Nat.floor_natCast]
  have step (j) (lt : j < ms.length) (v) (old : R j v) :
      ∃ y, Runs p totalCmd (v.set "a" j) y ∧ R (j+1) y := by
    let i : Fin ms.length := ⟨j,lt⟩
    let u := v.set "a" j
    have fr : Same a u totalNames := old.1.set (by decide) _
    have r₁ : (val u.mem selMass:ℝ) = f i :=
      (g.copy fr (by decide)).selected (name:="u") (i:=i) (l:=l) rfl ((fr.num _ (by decide)).trans lab)
    have next : (val u.mem (r "prob"+selMass):ℝ) = partialSum Fin.val f (j+1) := by
      change ((num v "prob"+val u.mem selMass:ℚ):ℝ) = _
      rw [Rat.cast_add,old.2.1,r₁]
      exact (partialNext (ord:=Fin.val) (fun _ _ e => Fin.ext e) f i).symm
    let w := u.set "prob" (val u.mem (r "prob"+selMass))
    have fw : Same a w totalNames := fr.set (by decide) _
    have amount : (val w.mem (r "worst"+selFee):ℝ) = partialSum Fin.val k (j+1) := by
      change ((num v "worst"+val u.mem selMass*val u.mem (Finite.offset (r "a")):ℚ):ℝ) = _
      rw [Rat.cast_add,Rat.cast_mul,old.2.2,r₁,(g.copy fr (by decide)).offset (i:=i) rfl]
      exact (partialNext (ord:=Fin.val) (fun _ _ e => Fin.ext e) k i).symm
    have p₁ := setReal (s:="prob") (partialSize (l:=14) (f:=f) B g.card
      (fun i => (g.prob l i).up (by unfold B;omega)) _ _) (h.cap (by decide)) next
    have p₂ := setReal (s:="worst") (partialSize (l:=14) (f:=k) B g.card (g.feeTerm l) _ _)
      (h.cap (by decide)) amount
    exact ⟨_,p₁.cons (p₂.cons .skip),fw.set (by decide) _,next,amount⟩
  obtain ⟨v,go,fr,p₁,p₂⟩ := iterate (p:=p) (s:="a") (R:=R) count (g.size.trans h.fuel) z₀ step
  rw [partialLast (fun i => i.isLt)] at p₁ p₂
  exact ⟨v,.cons (.set rfl (fit_zero _)) (.cons (.set rfl (fit_zero _)) (.cons go .nil)),fr,p₁,p₂⟩

end FixedPoint.Online.Proof.Rational
