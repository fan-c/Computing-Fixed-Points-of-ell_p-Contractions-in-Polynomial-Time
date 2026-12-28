import Machine.FnSample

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

def multiplier := 64*r "d"
def subtotalPay := multiplier * ((r "incidence"+r "other")+r "resid"/r "nu")
def prizeExpr := ceilE subtotalPay / multiplier
def payInit := beginPay ++ [scanReward,set "prize" prizeExpr]
def payTemps := "prize" :: (sampleKeys ++ chargeKeys)

open View.Ticket

theorem awardEq (g : Ledger p P level z ms r₀' c₀ l a) (f : Same a v changeKeys)
    (pick : Pick.Minimum c₀ l) (d : Fin p.x.d) (x : ℝ)
    (hit : (num v "incidence":ℝ) = flag (∃ i, (Pick.ticket c₀ l pick).inc i d x))
    (o : (num v "other":ℝ) = flag (d = l.1 ∧ side (z.view.m d) x ≠ l.2))
    (res : (num v "resid":ℝ) = (Pick.ticket c₀ l pick).residual d x) :
    (val v.mem prizeExpr:ℝ) = (Pick.ticket c₀ l pick).prize d x := by
  let t := Pick.ticket c₀ l pick
  have nu : (num v "nu":ℝ) = t.ν := by
    rw [f.num _ (by decide),g.nu,normalizerEq g.report.final pick]
  have mult : (val v.mem multiplier:ℝ) = rate (Fin p.x.d) := by
    change ((64*num v "d":ℚ):ℝ) = _
    rw [(g.constants f).d,Rat.cast_mul,Rat.cast_natCast,Rat.cast_ofNat];rfl
  have sub : (val v.mem subtotalPay:ℝ) = rate (Fin p.x.d) * t.reward d x := by
    change ((val v.mem multiplier*((num v "incidence"+num v "other")+
      num v "resid"/num v "nu"):ℚ):ℝ) = _
    rw [Rat.cast_mul,Rat.cast_add,Rat.cast_add,Rat.cast_div,mult,hit,o,res,nu];rfl
  change (((⌈val v.mem subtotalPay⌉₊:ℚ)/val v.mem multiplier:ℚ):ℝ) = _
  rw [Rat.cast_div,Rat.cast_natCast,Check.up_cast,sub,mult];rfl

end FixedPoint.Online.Proof.Rational
