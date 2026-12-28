import Machine.FnBookAppend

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

set_option maxHeartbeats 2200000 in
theorem emitOuter (h : Budget p (rounded P p.x.snap) (boardWidth p P level))
    (rd : Game.Ready z) (g : Paired p P level z ms q k₁ wit a) :
    ∃ label v l, (∀ i, pairing wit.c (z.view.table (scale (rounded P p.x.snap)) q label) ≤ pairing wit.c (z.view.table (scale (rounded P p.x.snap)) q i)) ∧
      let m : z.view.Move (scale (rounded P p.x.snap)) := ⟨label,k₁,wit⟩
      Front p packOuter a v ∧ v.backend = a.backend ∧ Book p P level z (ms++[(show (boxGame p P level z).M from m)]) v ∧ Wire v coarseLen l ∧
        l.length = (boxGame p P level z).n+1 ∧ (part l 0:ℝ) = (z.view.rows (scale (rounded P p.x.snap))).c m ∧
        (∀ i, (part l (1+i.val):ℝ) = (z.view.rows (scale (rounded P p.x.snap))).g m ((orders (rounded P p.x.snap)).cols i)) ∧
        Bits.Short ((boardWidth p P level).W 13) ((z.view.rows (scale (rounded P p.x.snap))).c m) ∧ ∀ i, Bits.Short ((boardWidth p P level).W 13) ((z.view.rows (scale (rounded P p.x.snap))).g m i) := by
  let X := rounded P p.x.snap
  let G := boxGame p P level z
  obtain ⟨b,r₁,bk,grad⟩ := gradientRun h rd g
  obtain ⟨l,u,r₂,uk,st,label,best⟩ := selectLabel h grad
  let m : z.view.Move (scale X) := ⟨l,k₁,wit⟩
  have stored := st.store (l:=l) label
  obtain ⟨v,send,wireOK⟩ := mapAll (ms:=ms) h stored st.pair.base.const st.pair.base.outer
  have saved := stored.copy (v:=v) (fun s e _ _ => wireOK.same.heap s
    ((by decide : ∀ s ∈ savedKeys, s ∉ rowWireNames) s e) _ _ _)
  obtain ⟨r₃,next⟩ := pushMove h (bookCopy st.pair.base.book wireOK.same (by decide)) g.base.room saved
  let y := v.set "numOuter" (ms.length+1:ℕ)
  let packet := data y.mem (G.n+1)
  have len : packet.length = G.n+1 := by simp [packet,data]
  have count : ⌊val y.mem coarseLen⌋₊ = G.n+1 := by
    change ⌊num y "nc"+1⌋₊ = _
    rw [next.base.full.1.1.constants.nc,← Nat.cast_succ,Nat.floor_natCast];rfl
  refine ⟨l,y,packet,best,.cons r₁ (.cons r₂ (send.append (.cons r₃ .nil))),
    wireOK.same.state.trans (uk.trans bk),next,⟨count.trans len.symm,by rw [len]⟩,
    len,?_,?_,stored.offsetWidth,stored.width⟩
  · rw [readPacket (by omega)];exact wireOK.head
  intro i
  have lt : i.val < G.n := i.isLt
  rw [readPacket (by omega)];exact wireOK.slots i i.isLt

def outerWork (size : Games.Fits p P level)
    (h : Budget p (rounded P p.x.snap) (boardWidth p P level))
    (hn : n+1 ≤ (rounded P p.x.snap).rounds) (rd : Game.Ready z) :
    OuterWork (p:=p) (P:=P) (w:=z.view) (B:=gameBoard p P level) (Book p P level z) where
  tableAt := Active p P level z
  combined := Mixture p P level z
  picked := Picked p P level z
  pair := Paired p P level z
  frame := bookLocal
  data _ _ _ := outerData h rd
  signs ms q := signs h q ms
  scan _ _ _ _ g _ := scan h g
  detail := detail size h rd hn
  emit _ _ _ _ _ := emitOuter h rd

end FixedPoint.Online.Proof.Rational
