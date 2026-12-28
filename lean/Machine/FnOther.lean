import Machine.FnChargeLoop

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

open Slices
variable {d : Fin p.x.d} {e : (scale (rounded P p.x.snap)).Edge}
  {t : z.view.Ticket (scale (rounded P p.x.snap))}

variable {i : Fin ms.length} {s : Bool}

def otherExpr :=
  eq (r "j") (Finite.axis (r "winner")) *
    (1-eq (lt (Finite.med (r "j")) (r "sample")) (Finite.sign (r "winner")))

theorem flagWidth (Q : Prop) (n : ℕ) : Short n (flag Q) := by
  by_cases h : Q
  · rw [flag_yes h];exact Bits.one.up (Nat.zero_le _)
  rw [flag_no h];exact Bits.zero.up (Nat.zero_le _)

set_option maxHeartbeats 1500000 in
theorem otherEq (g : Ledger p P level z ms r₀' c₀ l a) (pt : Site (p:=p) a v d x) :
    (val v.mem otherExpr:ℝ) = flag (d = l.1 ∧ side (z.view.m d) x ≠ l.2) := by
  have win := (pt.same.num "winner" (by decide)).trans g.win
  have h : ⌊(hypNum l:ℚ)/2⌋₊ = l.1.val := by
    rw [Nat.floor_eq_iff (by positivity),le_div_iff₀ (by norm_num),div_lt_iff₀ (by norm_num)]
    have z : hypNum l / 2 = l.1.val := hypDiv _
    exact ⟨by exact_mod_cast (by omega : l.1.val*2 ≤ hypNum l),
      by exact_mod_cast (by omega : hypNum l < (l.1.val+1)*2)⟩
  have med : (cell v "1/med" d.val 0:ℝ) = z.view.m d := (g.readTable pt.same d).med
  have axis : (d.val:ℚ) = l.1.val ↔ d = l.1 := by simp [Fin.ext_iff]
  have matchSide : (if cell v "1/med" d.val 0 < num v "sample" then (1:ℚ) else 0) =
      (hypNum l:ℚ) - 2*l.1.val ↔ side (z.view.m d) x = l.2 := by
    have lt : cell v "1/med" d.val 0 < num v "sample" ↔ z.view.m d < x := by
      rw [← med,← pt.sample,Rat.cast_lt]
    rw [if_congr lt rfl rfl]
    rcases l with ⟨j,_|_⟩ <;> by_cases q : z.view.m d < x <;> simp [side,q,hypNum]
  change (((if num v "j" = (⌊num v "winner"/2⌋₊:ℚ) then 1 else 0) *
    (1-(if (if cell v "1/med" ⌊num v "j"⌋₊ 0 < num v "sample" then 1 else 0) =
      num v "winner"-2*(⌊num v "winner"/2⌋₊:ℚ) then 1 else 0)):ℚ):ℝ) = _
  rw [win,h,pt.axis,Nat.floor_natCast,if_congr axis rfl rfl,if_congr matchSide rfl rfl]
  by_cases e : d = l.1
  · subst d;by_cases s : side (z.view.m l.1) x = l.2 <;> simp [s,flag]
  simp [e,flag]

end FixedPoint.Online.Proof.Rational
