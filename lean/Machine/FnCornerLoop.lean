import Machine.FnCorner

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
theorem cornerRow (h : Budget p (rounded P p.x.snap) (boardWidth p P level))
    (g : Report p P level z ms r₀' c₀ a) (lab : num a "u" = hypNum l)
    (d : Fin p.x.d) (k : Fin (marks (rounded P p.x.snap)))
    (step : CornerSum ms r₀' l a (flat d k * Design.S (rounded P p.x.snap)) v)
    (axis : num v "j" = d.val) :
    let X := rounded P p.x.snap
    ∃ y, Runs p (times "f" (r "S") cornerCmd) (v.set "c" k.val) y ∧
      CornerSum ms r₀' l a ((flat d k+1)*Design.S X) y ∧ num y "j" = d.val := by
  intro X
  obtain ⟨t,tag⟩ := markAt X k.isLt
  let b := v.set "c" k.val
  let R := fun i (u : Point S) => CornerSum ms r₀' l a (flat d k * Design.S X+i) u ∧
    num u "j" = d.val ∧ num u "c" = k.val
  have init : R 0 b := ⟨step.set (by decide) _,axis,rfl⟩
  have cnt : ⌊val b.mem (r "S")⌋₊ = Design.S X := by
    rw [reg,init.1.1.num _ (by decide),g.const.basis,Nat.floor_natCast]
  have one (i) (lt : i < Design.S X) (u) (f : R i u) :
      ∃ y, Runs p cornerCmd (u.set "f" i) y ∧ R (i+1) y := by
    obtain ⟨key,e⟩ := (digitsOf (scale X).shape).surjective ⟨i,by rw [dimEq];exact lt⟩
    have ek := congrArg Fin.val e
    rw [digitsOf_val] at ek
    change keyPos (scale X).shape key = i at ek
    let j : View.Coord (scale X) := (d,t,key)
    have pos : coord X j = flat d k*Design.S X+i := by
      change (d.val*marks X + (scale X).markNumber t)*Design.S X+keyPos (scale X).shape key = _
      rw [tag,ek];rfl
    have stay : CornerSum ms r₀' l a (coord X j) (u.set "f" i) := by
      rw [pos];exact f.1.set (by decide) _
    have face : AtCoord (p:=p) X j (u.set "f" i) :=
      ⟨f.2.1,(f.2.2.trans (congrArg Nat.cast tag.symm)),congrArg Nat.cast ek.symm⟩
    obtain ⟨y,rn,new,ax,mk⟩ := cornerStep h g lab stay face
    rw [pos] at new
    exact ⟨y,rn,new,ax.trans f.2.1,mk.trans f.2.2⟩
  obtain ⟨y,go,c,j,_⟩ := iterate (p:=p) (s:="f") (R:=R) cnt
    ((Tariff.Finite.fits X).basis.trans h.fuel) init one
  rw [Nat.succ_mul];exact ⟨y,go,c,j⟩

theorem cornerRun (h : Budget p (rounded P p.x.snap) (boardWidth p P level))
    (g : Report p P level z ms r₀' c₀ a) (lab : num a "u" = hypNum l)
    (start : (num a "worst":ℝ) = initialPay ms r₀' l) :
    ∃ v, Runs p cornersCmd a v ∧ Same a v cornerNames ∧ (num v "worst":ℝ) = worstPay ms r₀' l := by
  let X := rounded P p.x.snap
  let R := fun j => CornerSum ms r₀' l a (j*Design.S X)
  have init : R 0 a := by
    refine ⟨.refl _,?_⟩
    rw [zero_mul,partialFirst,add_zero,start]
  have cnt (d : Fin p.x.d) (u) (f : R (d.val*marks X) u) :
      ⌊val (u.set "j" d.val).mem (r "marks")⌋₊ = marks X := by
    rw [reg,(f.set (name:="j") (by decide) d.val).1.num _ (by decide),g.const.marks,Nat.floor_natCast]
  obtain ⟨v,go,fr,eq⟩ := traverse (p:=p) (j:="j") (e:="c") (R:=R)
    (dimension g.const) (axisRoom h) ((Tariff.Finite.fits X).marks.trans h.fuel) init
    cnt (fun d t _ f ax => cornerRow h g lab d t f ax) (fun _ _ f => f.set (by decide) _)
  have size : p.x.d*marks X*Design.S X = linear X := by rw [linearEq,nfEq,Fintype.card_fin];ring
  erw [size,partialLast (coordLt X)] at eq
  exact ⟨v,go,fr,eq⟩

end FixedPoint.Online.Proof.Rational
