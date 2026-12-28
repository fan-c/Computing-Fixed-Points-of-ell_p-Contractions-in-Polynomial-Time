import Machine.FnPostWidth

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

set_option maxHeartbeats 1800000 in
theorem normalizeStep (h : Budget p (rounded P p.x.snap) (boardWidth p P level))
    (g : Report p P level z ms r₀' c₀ a) (win : Winning c₀ l a)
    (i : Fin ms.length) (f : Normalizing p P level z ms r₀' l a i.val v) :
    ∃ y, Runs p postCmd (v.set "a" i.val) y ∧ Normalizing p P level z ms r₀' l a (i.val+1) y := by
  let b := v.set "a" i.val
  have fb : Same a b postKeys := f.same.set (by decide) _
  have gb := g.copy fb (by decide)
  have mass := gb.selected (name:="winner") (l:=l) (i:=i) rfl
    ((fb.num "winner" (by decide)).trans win.idx)
  have ratio : (val b.mem postExpr:ℝ) = post ms r₀' l i := by
    change ((val b.mem (pickedMass "winner")/num b "den":ℚ):ℝ) = _
    rw [Rat.cast_div,fb.num _ (by decide),win.den,mass,post,probIdentity g.final]
  let w := b.write ⟨"1/posterior",i.val,0,0⟩ (val b.mem postExpr)
  have f₁ : Same a w postKeys := fb.write (by decide) _ _ _
  have eq : (cell w "1/posterior" i.val 0:ℝ) = post ms r₀' l i := by
    unfold w;rw [afterWrite,if_pos (by simp),ratio]
  let next := r "nu"+Finite.posterior (r "a")*Finite.offset (r "a")
  have idx : ⌊val w.mem (r "a")⌋₊ = i.val := Nat.floor_natCast _
  have e : (val w.mem next:ℝ) = normalizer ms r₀' l (i.val+1) := by
    change ((num v "nu"+cell w "1/posterior" ⌊val w.mem (r "a")⌋₊ 0 *
      val w.mem (Finite.offset (r "a")):ℚ):ℝ) = _
    rw [idx,Rat.cast_add,Rat.cast_mul,f.nu,eq,(g.copy f₁ (by decide)).offset (i:=i) rfl,
      normalizer,normalizer,partialNext (ord:=Fin.val) (fun _ _ e => Fin.ext e) _ i,add_assoc];rfl
  have r₁ : Runs p (put "posterior" (r "a") postExpr) b w :=
    .put (Nat.floor_natCast _) rfl rfl rfl (store (h.cap (by decide)) (g.postWidth l i) ratio)
  have r₂ := setReal (s:="nu") (g.normWidth h l _) (h.cap (by decide)) e
  refine ⟨_,r₁.cons (r₂.cons .skip),f₁.set (by decide) _,e,?_⟩
  intro j lt
  rcases Nat.lt_succ_iff_lt_or_eq.mp lt with e|e
  · change (cell w "1/posterior" j.val 0:ℝ) = _
    unfold w;rw [afterWrite,if_neg (by simp [e.ne])];exact f.rows j e
  have eqn : j=i := Fin.ext e
  subst j;exact eq

def AfterChoice (p : Env S) [NeZero p.x.d] (P : Problem (Fin p.x.d)) (level : ℕ)
    (z : Bank (Design.scale (rounded P p.x.snap)) (n+1))
    (t : z.view.Ticket (scale (rounded P p.x.snap))) (v : Point S) :=
  ∃ ms r, ∃ c : (boxGame p P level z).Cert, ∃ l, ∃ pick : Pick.Minimum c l,
    Report p P level z ms r c v ∧ t = Pick.ticket c l pick ∧
      num v "winner" = hypNum l ∧ (num v "nu":ℝ) = t.ν ∧
      ∀ j : Fin ms.length, (cell v "1/posterior" j.val 0:ℝ) = post ms r l j

end FixedPoint.Online.Proof.Rational
