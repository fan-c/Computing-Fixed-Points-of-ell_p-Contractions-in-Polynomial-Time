import Machine.FnCellFrame

noncomputable section
namespace FixedPoint.Online.Proof.Rational
open Bits Cells Selection RatGame
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {b : Tariff.Size} {D : Band b} {x y r₀ : ℝ}

open Design
variable {J : Type} [Fintype J] [Nonempty J] {X : Data J} {B : Band (Tariff.Finite.capacity X)}
local instance (s : String) : Decidable (Init.legalName s) := by unfold Init.legalName;infer_instance
local instance (d s : String) : Decidable (Init.other d s) := by unfold Init.other;infer_instance

open Slices
variable {u₀ : Profile} {st : FixedPoint.State J} {d : J}

variable {t : (Design.scale X).Mark} {q : ℕ}

variable {m₀ : u₀.Models st d}

def gapExpr := hi (r "startCell"-Finite.med (r "j")) (Finite.med (r "j")-r "endCell")
def isInt := eq (r "frac") 0
def intCap := put₂ "cap" (r "j") (r "c") (r "pw"/2)
def fracCap := put₂ "cap" (r "j") (r "c") (9*r "pw"/16)
def capCmd := C.cond isInt intCap fracCap

theorem capShort (h : Budget p X B) (g : Measured X u₀ (B.W 0)) (m : u₀.Models st d)
    (i : (Design.scale X).Mark) : Short (B.W 12) (capVal X m i) := by
  have s := pwWidth h (gapShort g m i) (by decide)
  unfold capVal
  apply shortMul _ s
  split
  · rw [one_div];exact (litTwo B).inv
  · exact shortDiv (by simpa using shortLit (l:=10) (n:=9) B (by decide))
      (by simpa using shortLit (l:=10) (n:=16) B (by decide))

theorem capStore (h : Budget p X B) (g : Measured X u₀ (B.W 0))
    (c : AtCell p X m₀ t j a) (pw : (num a "pw":ℝ) = X.power (gap X m₀ t)) :
    ∃ v, Runs p capCmd a v ∧ Saved j ((Design.scale X).markNumber t) "cap" (capVal X m₀ t) a v := by
  have test : val a.mem isInt = 1 ↔ X.p-1 = (⌊X.p-1⌋₊:ℝ) := by
    have e : num a "frac" = 0 ↔ X.p-1 = (⌊X.p-1⌋₊:ℝ) := by
      rw [← Rat.cast_eq_zero (α:=ℝ),c.c.frac,sub_eq_zero]
    change (if num a "frac" = 0 then (1:ℚ) else 0) = 1 ↔ _
    rw [← e];simp
  have width := capShort h g m₀ t
  by_cases tie : X.p-1 = (⌊X.p-1⌋₊:ℝ)
  · have yes := test.mpr tie
    have e : (val a.mem (r "pw"/2):ℝ) = capVal X m₀ t := by
      change ((num a "pw"/2:ℚ):ℝ) = _
      rw [Rat.cast_div,Rat.cast_ofNat,pw,capVal,if_pos tie];ring
    obtain ⟨v,run,save⟩ := c.put (s:="cap") (e:=r "pw"/2) h (by decide) e width (by decide)
    exact ⟨v,fun _ => .internal (by simp [Point.cursor,step,dispatch,capCmd,yes,intCap]) rfl rfl (run _),save⟩
  have no := test.not.mpr tie
  have e : (val a.mem (9*r "pw"/16):ℝ) = capVal X m₀ t := by
    change ((9*num a "pw"/16:ℚ):ℝ) = _
    rw [Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_ofNat,pw,capVal,if_neg tie];ring
  obtain ⟨v,run,save⟩ := c.put (s:="cap") (e:=9*r "pw"/16) h (by decide) e width (by decide)
  exact ⟨v,fun _ => .internal (by simp [Point.cursor,step,dispatch,capCmd,no,fracCap]) rfl rfl (run _),save⟩

def priceCmd := [Finite.power gapExpr,capCmd,Finite.power (r "endCell"-r "startCell"),
  put₂ "penalty" (r "j") (r "c") (hi 0 (r "pw"-r "zeta"))]
def priceKeys := ["2/cap","2/penalty"] ++ powerKeys

set_option maxHeartbeats 1300000 in
theorem pricesRun (h : Budget p X B) (g : Measured X u₀ (B.W 0))
    (c : AtCell p X m₀ t j a) :
    ∃ v, Front p priceCmd a v ∧ Same a v priceKeys ∧
      Writes j ((Design.scale X).markNumber t) a v ∧
      (cell v "2/cap" j ((Design.scale X).markNumber t):ℝ) = capVal X m₀ t ∧
      (cell v "2/penalty" j ((Design.scale X).markNumber t):ℝ) = penalty X m₀ t := by
  have e : (val a.mem gapExpr:ℝ) = gap X m₀ t := by
    change ((max (num a "startCell"-cell a "1/med" ⌊num a "j"⌋₊ 0)
      (cell a "1/med" ⌊num a "j"⌋₊ 0-num a "endCell"):ℚ):ℝ) = _
    rw [c.index,Nat.floor_natCast,Rat.cast_max,Rat.cast_sub,Rat.cast_sub,c.left,c.med,c.right];rfl
  obtain ⟨u,run,f,z⟩ := runPower h c.c e (gapShort g m₀ t) (by decide) (by decide)
  have cu := c.frame f (by decide)
  obtain ⟨v,s,save⟩ := capStore h g cu z
  have cv := cu.frame save.same (by decide)
  have width : (val v.mem (r "endCell"-r "startCell"):ℝ) = spanSize X m₀ t := by
    change ((num v "endCell"-num v "startCell":ℚ):ℝ) = _
    rw [Rat.cast_sub,cv.right,cv.left];rfl
  obtain ⟨y,k,fr,pow⟩ := runPower h cv.c width (sizeShort g m₀ t) (by decide) (by decide)
  have cy := cv.frame fr (by decide)
  have value : (val y.mem (hi 0 (r "pw"-r "zeta")):ℝ) = penalty X m₀ t := by
    change ((max 0 (num y "pw"-num y "zeta"):ℚ):ℝ) = _
    rw [Rat.cast_max,Rat.cast_zero,Rat.cast_sub,pow,cy.c.zeta,max_comm];rfl
  obtain ⟨b,m,keep⟩ := cy.put (s:="penalty") (e:=hi 0 (r "pw"-r "zeta")) h (by decide)
    value (penaltyShort h g m₀ t) (by decide)
  refine ⟨b,.cons run (.cons s (.cons k (.cons m .nil))),
    (((f.more (ys:=priceKeys) (by decide)).trans (save.same.more (by decide))).trans
      (fr.more (by decide))).trans (keep.same.more (by decide)),
    (((preserve f (by decide) (by decide)).thenWrite save.writes).thenWrite
      (preserve fr (by decide) (by decide))).thenWrite keep.writes,?_,keep.value⟩
  rw [keep.same.cell _ (by decide),fr.cell _ (by decide)]
  exact save.value

end FixedPoint.Online.Proof.Rational
