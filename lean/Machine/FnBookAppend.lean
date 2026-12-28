import Machine.FnRowPacket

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

variable {k₁ : Fin p.x.d → Fin (scale (rounded P p.x.snap)).N} {d : Fin p.x.d}
  {x₁ : Inner.Key (scale (rounded P p.x.snap)).shape → ℝ}

open Check
variable {ts : List (innerBox p P level z k₁).M}

variable {cert : (innerBox p P level z k₁).Cert} {wit : z.view.Witness (scale (rounded P p.x.snap)) k₁}

variable {l h₀ : Hyp (Fin p.x.d)}
  {t : (scale (rounded P p.x.snap)).Mark}
  {u₀ : (scale (rounded P p.x.snap)).shape.Key}

def prefixRow := send 0 (Finite.offset (r "outer"))
variable {move : z.view.Move (scale (rounded P p.x.snap))}

theorem mapAll (h : Budget p (rounded P p.x.snap) (boardWidth p P level))
    (g : StoredMove (rounded P p.x.snap) (boardWidth p P level) z.view a ms.length move)
    (c : Constants p (rounded P p.x.snap) a) (idx : num a "outer" = ms.length) :
    ∃ v, Front p [prefixRow,rowWireLoop] a v ∧
      Mapped (rounded P p.x.snap) z.view move a (nc (rounded P p.x.snap)) v := by
  let X := rounded P p.x.snap
  let b := record a 0 (cell a "1/intercept" ms.length 0)
  have init : Mapped X z.view move a 0 b :=
    ⟨(Same.refl _).write (by decide) _ _ _,by unfold b;rw [wire_record,if_pos rfl];exact g.offset,by simp⟩
  have go : Runs p prefixRow a b := .put rfl rfl rfl
    (by change cell a "1/intercept" ⌊num a "outer"⌋₊ 0 = _;rw [idx,Nat.floor_natCast])
    (store (h.cap (by decide)) g.offsetWidth g.offset)
  have cnt : ⌊val b.mem (r "hyps")⌋₊ = Fintype.card (Hyp (Fin p.x.d)) := by
    rw [reg,init.same.num _ (by decide),c.hyps,Nat.floor_natCast]
  have next (d : Fin (Fintype.card (Hyp (Fin p.x.d)))) (u) (f : Mapped X z.view move a (d.val*linear X) u) :
      ⌊val (u.set "u" d.val).mem (r "linear")⌋₊ = linear X := by
    rw [reg,(f.set _).same.num _ (by decide),c.linear,Nat.floor_natCast]
  obtain ⟨v,rn,fin⟩ := traverse (p:=p) (R:=Mapped X z.view move a) (j:="u") (e:="a") cnt
    ((sideCount X).trans h.fuel) ((linearRoom X).trans h.fuel) init next
    (fun j k _ f u => mapEntry h g c idx j k f u) (fun _ _ f => f.set _)
  rw [ncEq];exact ⟨v,.cons go (.cons rn .nil),fin⟩

theorem pushMove (h : Budget p (rounded P p.x.snap) (boardWidth p P level))
    (old : Book p P level z ms a) (left : ms.length < (boxGame p P level z).N)
    (next : StoredMove (rounded P p.x.snap) (boardWidth p P level) z.view a ms.length move) :
    let v := a.set "numOuter" (ms.length+1:ℕ)
    Runs p (inc "numOuter" 1) a v ∧ Book p P level z (ms++[show (boxGame p P level z).M from move]) v := by
  intro v
  have f : Same a v ["numOuter"] := (Same.refl _).set (by decide) _
  have len : ms.length+1 ≤ p.W := Nat.le_trans left ((boxGame p P level z).steps.trans h.digit)
  have inc1 : val a.mem (r "numOuter"+1) = ((ms.length+1:ℕ):ℚ) := by
    change num a "numOuter"+1 = _
    rw [old.count,Nat.cast_add,Nat.cast_one]
  have keep (i) (s) (e : s ∈ savedKeys) (j k) : cube v s i j k = cube a s i j k :=
    f.heap s ((by decide : ∀ s ∈ savedKeys, s ∉ ["numOuter"]) s e) _ _ _
  refine ⟨.set inc1 (fit_nat len),old.base.copy f (by decide),?_,?_⟩
  · simp only [List.length_append,List.length_singleton];rfl
  exact snocForall ms move (fun i m => StoredMove (rounded P p.x.snap) (boardWidth p P level) z.view v i m)
    (fun i => (old.rows i).copy (keep _)) (next.copy (keep _))

end FixedPoint.Online.Proof.Rational
