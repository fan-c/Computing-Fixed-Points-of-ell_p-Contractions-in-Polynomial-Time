import Machine.FnInnerBase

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

def innerHeader := [send 0 (r "nf"),send 1 (r "fee")]
def innerFaces := block [send (2+r "v") (-2),send (2+r "nf"+r "v") 2]
def headerNames := ["v","1/wire"]
structure Faces (a : Point S) (m i : ℕ) (v : Point S) : Prop where
  same : Same a v headerNames
  zero : wire v 0 = m
  one : wire v 1 = num a "fee"
  low : ∀ j < i, wire v (2+j) = -2
  high : ∀ j < i, wire v (2+m+j) = 2

omit [NeZero p.x.d] in
theorem faceRow (f : Faces a m i v) (lt : i<m) (dim : num a "nf" = m)
    (neg : bitsOK p.W (-2)) (pos : bitsOK p.W 2) :
    ∃ u, Runs p innerFaces (v.set "v" i) u ∧ Faces a m (i+1) u := by
  let z := v.set "v" i
  let b := record z (2+i) (-2)
  let u := record b (2+m+i) 2
  have l : ⌊val z.mem (2+r "v")⌋₊ = 2+i := by
    change ⌊(2:ℚ)+i⌋₊ = _
    rw [← Nat.cast_ofNat (R:=ℚ) (n:=2),← Nat.cast_add,Nat.floor_natCast]
  have g : ⌊val b.mem (2+r "nf"+r "v")⌋₊ = 2+m+i := by
    change ⌊(2:ℚ)+num v "nf"+i⌋₊ = _
    rw [f.same.num _ (by decide),dim,← Nat.cast_ofNat (R:=ℚ) (n:=2),
      ← Nat.cast_add,← Nat.cast_add,Nat.floor_natCast]
  have atWire (k) : wire u k = if k=2+m+i then 2 else if k=2+i then -2 else wire v k := by
    unfold u b;rw [wire_record,wire_record];rfl
  refine ⟨u,Runs.cons (.put l rfl rfl (show val z.mem (-2) = -2 by
      change (0:ℚ)-2 = -2;norm_num) neg) (Runs.cons (.put g rfl rfl rfl pos) Runs.skip),
    ((f.same.set (by decide) _).write (by decide) _ _ _).write (by decide) _ _ _,
    by rw [atWire,if_neg (by omega),if_neg (by omega),f.zero],
    by rw [atWire,if_neg (by omega),if_neg (by omega),f.one],?_,?_⟩
  · intro j h
    rw [atWire,if_neg (by omega)];split
    · rfl
    exact f.low _ (by omega)
  intro j h
  rw [atWire];split
  · rfl
  rw [if_neg (by omega)];exact f.high _ (by omega)

set_option maxHeartbeats 1800000 in
theorem prepareInner (h : Budget p (rounded P p.x.snap) (boardWidth p P level))
    (rd : Game.Ready z) (g : Picked p P level z ms q k₁ a) :
    ∃ v l, Front p beginInner a v ∧ v.backend = a.backend ∧
      Opening (innerBox p P level z k₁) l ∧ Wire v fineHeader l ∧
      Trials p P level z ms q k₁ [] (v.set "numInner" 0) ∧ val v.mem (r "limit") = p.K := by
  let X := rounded P p.x.snap
  let B := boardWidth p P level
  let m := nf X
  let b := record (record a 0 m) 1 (num a "fee")
  have fee := (openingSize h (gameSize (p:=p) P level) rd).1
  have w := (Tariff.Finite.fits X).fine
  have front : Front p innerHeader a b :=
    .cons (.put rfl rfl rfl g.const.nf (fit_nat (p:=p) (w.trans h.digit)))
      (.cons (.put (by change ⌊(1:ℚ)⌋₊ = 1;norm_num) rfl rfl rfl
        (store (h.cap (by decide)) fee g.const.fee)) .nil)
  have init : Faces a m 0 b :=
    ⟨((Same.refl _).write (by decide) _ _ _).write (by decide) _ _ _,
      by simp [b,wire_record],by simp [b,wire_record],by simp,by simp⟩
  have cnt : ⌊val b.mem (r "nf")⌋₊ = m := by
    rw [reg,init.same.num _ (by decide),g.const.nf,Nat.floor_natCast]
  have wide : Short (B.W 6) 2 := litTwo B
  have neg : bitsOK p.W (-2) := store (h.cap (by decide)) wide.neg (by norm_num)
  have pos : bitsOK p.W 2 := store (h.cap (by decide)) wide (by norm_num)
  obtain ⟨v,go,f⟩ := iterate (p:=p) (s:="v") (R:=Faces a m) cnt (w.trans h.fuel) init
    (fun _ lt _ f => faceRow f lt g.const.nf neg pos)
  let l := data v.mem (2+2*m)
  have len : l.length = 2+2*m := by simp [l,data]
  have op : Opening (innerBox p P level z k₁) l := by
    refine ⟨len,?_,?_,?_,?_,fee.up (B.mono (by decide : 2 ≤ 6)),fun _ => ⟨wide.neg,wide⟩⟩
    · unfold l;rw [readPacket (by omega),f.zero];rfl
    · unfold l;rw [readPacket (by omega),f.one,g.const.fee];rfl
    · intro i
      have hi : i.val < m := i.isLt
      unfold l;rw [readPacket (by omega),f.low _ hi]
      change ((-2:ℚ):ℝ) = -2;norm_num
    intro i
    have hi : i.val < m := i.isLt
    change (Check.part l (2+m+i.val):ℝ) = 2
    unfold l;rw [readPacket (by omega),f.high _ hi];norm_num
  have wireOut : Wire v fineHeader l := by
    constructor
    · rw [len]
      change ⌊(2:ℚ)+2*num v "nf"⌋₊ = _
      rw [f.same.num _ (by decide),g.const.nf]
      have eq : (2:ℚ)+2*(nf (rounded P p.x.snap)) = ↑(2+2*m:ℕ) := by
        unfold m X;push_cast;rfl
      rw [eq,Nat.floor_natCast]
    rw [len]
  have copy := g.copy f.same (by decide)
  have st : Same v (v.set "numInner" 0) ["numInner"] := (Same.refl _).set (by decide) _
  exact ⟨v,l,front.append (.cons go .nil),f.same.state,op,wireOut,
    ⟨copy.copy st (by decide),by change (0:ℚ)=↑(0:ℕ);simp,fun i => Fin.elim0 i⟩,copy.const.lim⟩

end FixedPoint.Online.Proof.Rational
