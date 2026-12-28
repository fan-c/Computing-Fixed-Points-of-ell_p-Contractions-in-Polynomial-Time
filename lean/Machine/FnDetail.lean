import Machine.FnPairStep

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

set_option maxHeartbeats 1800000 in
theorem extractInner (h : Budget p (rounded P p.x.snap) (boardWidth p P level))
    (g : Trials p P level z ms q k₁ ts a)
    (f : Final (innerBox p P level z k₁) ts a.mem.reply cert) :
    ∃ v, Runs p extractPair a v ∧ v.backend = a.backend ∧
      Paired p P level z ms q k₁ (boundary z.view (gameBoard p P level) k₁ cert) v := by
  let w := boundary z.view (gameBoard p P level) k₁ cert
  let R := PairingAt p P level z k₁ w ms.length a
  have init : R 0 a := ⟨.refl _,fun _ _ _ _ _ _ => rfl,by simp⟩
  obtain ⟨v,run,y⟩ := iterate (p:=p) (s:="j") (R:=R) (dimension g.base.const) (axisRoom h) init
    (fun i lt _ y => pairStep (d:=⟨i,lt⟩) h g f y)
  refine ⟨v,run,y.same.state,refreshPicked g.base y.same (by decide) y.old,
    fun d => y.entries d d.isLt,?_⟩
  intro d e
  by_cases left : e=(k₁ d).castSucc
  · subst e;exact coefficientWidth g f d false
  by_cases right : e=(k₁ d).succ
  · subst e;exact coefficientWidth g f d true
  rw [(w.signs d).2.2 e left right];exact Bits.zero.up (Nat.zero_le _)

def detail (size : Games.Fits p P level)
    (h : Budget p (rounded P p.x.snap) (boardWidth p P level))
    (rd : Game.Ready z) (hn : n+1 ≤ (rounded P p.x.snap).rounds)
    (ms : List (boxGame p P level z).M) (q : View.Key (scale (rounded P p.x.snap)) → ℝ)
    (k : Fin p.x.d → Fin (scale (rounded P p.x.snap)).N) :
    InnerLayout (p:=p) (P:=P) z.view (gameBoard p P level) k
      (Picked p P level z ms q k) (Paired p P level z ms q k) where
  records := Trials p P level z ms q k
  trialParts := innerTrial size h rd hn ms q k
  prepare _ := prepareInner h rd
  coefficients _ _ _ := extractInner h

end FixedPoint.Online.Proof.Rational
