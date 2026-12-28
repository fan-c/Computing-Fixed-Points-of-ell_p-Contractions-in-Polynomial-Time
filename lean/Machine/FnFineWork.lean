import Machine.FnPackHistory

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

set_option maxHeartbeats 2400000 in
theorem submitInner (h : Budget p (rounded P p.x.snap) (boardWidth p P level))
    (g : Evaluated p P level z ms q k₁ ts x₁ a)
    (miss : ¬ (rounded P p.x.snap).test (point (scale (rounded P p.x.snap)) z.view k₁ x₁)) :
    let m := sample z.view (gameBoard p P level) k₁ x₁ miss
    ∃ v l, Front p packFine a v ∧ v.backend = a.backend ∧
      Trials p P level z ms q k₁ (ts++[m]) v ∧ Wire v fineLen l ∧ l.length = (innerBox p P level z k₁).n + 1 ∧
      (part l 0:ℝ) = (innerBox p P level z k₁).U.c m ∧ (∀ i, (part l (1+i.val):ℝ) = (innerBox p P level z k₁).U.g m ((innerBox p P level z k₁).order i)) ∧
      Bits.Short ((boardWidth p P level).W 10) ((innerBox p P level z k₁).U.c m) ∧ ∀ i, Bits.Short ((boardWidth p P level).W 10) ((innerBox p P level z k₁).U.g m i) := by
  intro m
  let X := rounded P p.x.snap
  let G := innerBox p P level z k₁
  let b := record a 0 0
  have init : Packing p P level z k₁ x₁ ts.length a 0 b :=
    ⟨(Same.refl _).write (by decide) _ _ _,fun _ _ _ => rfl,by simp [b,wire_record],by simp⟩
  have dim := dimension ((g.face h ⟨0,NeZero.pos _⟩).copy init.same (by decide)).base.const
  obtain ⟨v,r₁,f⟩ := iterate (p:=p) (s:="j") (R:=Packing p P level z k₁ x₁ ts.length a)
    dim (axisRoom h) init (fun i lt _ r => packAxis (d:=⟨i,lt⟩) h g r)
  obtain ⟨r₂,trials⟩ := historyStep h g f miss
  let y := v.set "numInner" (ts.length+1:ℕ)
  let l := data y.mem (G.n+1)
  have len : l.length = G.n+1 := by simp [l,data]
  have cnt : ⌊val y.mem fineLen⌋₊ = G.n+1 := by
    change ⌊num y "nf"+1⌋₊ = _
    rw [trials.base.const.nf,← Nat.cast_succ,Nat.floor_natCast];rfl
  refine ⟨y,l,.cons (.put rfl rfl rfl rfl (fit_zero _)) (.cons r₁ (.cons r₂ .nil)),f.same.state,
    trials,⟨cnt.trans len.symm,by rw [len]⟩,len,?_,?_,Bits.zero.up (Nat.zero_le _),?_⟩
  · rw [readPacket (by omega)]
    change (wire v 0:ℝ) = 0
    rw [f.head,Rat.cast_zero]
  · intro i
    have lt : i.val < G.n := i.isLt
    rw [readPacket (by omega)]
    change (wire v (1+i.val):ℝ) = G.U.g m ((orders X).rows i)
    obtain ⟨⟨d,k⟩,rfl⟩ := (orders X).rows.symm.surjective i
    rw [Equiv.apply_symm_apply,inner_index,← add_assoc]
    exact (f.rows d d.isLt).2 k
  intro i
  exact (g.face h i.1).width i.2

def innerTrial (size : Games.Fits p P level)
    (h : Budget p (rounded P p.x.snap) (boardWidth p P level))
    (rd : Game.Ready z) (hn : n+1 ≤ (rounded P p.x.snap).rounds)
    (ms : List (boxGame p P level z).M) (q : View.Key (scale (rounded P p.x.snap)) → ℝ)
    (k : Fin p.x.d → Fin (scale (rounded P p.x.snap)).N) :
    FineWork (p:=p) (P:=P) (w:=z.view) (B:=gameBoard p P level) (k:=k)
      (Trials p P level z ms q k) where
  atSite := Located p P level z ms q k
  evaluated := Evaluated p P level z ms q k
  frame := trialsLocal
  build _ _ _ := buildQuery size h rd hn
  evaluate _ _ _ _ _ := readAnswer h
  form _ _ _ := submitInner h

end FixedPoint.Online.Proof.Rational
