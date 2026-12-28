import Machine.FnCap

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

theorem Measured.areaBound {l : ℕ} (g : Measured X u₀ (B.W 0)) (s : Short (B.W l) x) :
    Short (B.W (l+1)) (g.curve.area x) := by
  have m : Width g.curve (B.W l) := ⟨fun i _ => (g.width i).up (B.mono (Nat.zero_le _)),
    fun i _ => (g.height i).up (B.mono (Nat.zero_le _))⟩
  have e := roomSize B l g.len
  unfold Slices.room at e
  exact (m.area s).up (by omega)

theorem Measured.readEq (g : Measured X u₀ w) (e : x ∈ Set.Icc (0:ℝ) 1) :
    u₀.read x = g.curve.area x / g.curve.area 1 := by
  rw [Profile.read_eq,min_eq_left e.2,min_eq_right e.1,g.integral,g.integral]

theorem meanEq (g : Measured X u₀ w) (m : u₀.Models st d) (i : (Design.scale X).Mark) :
    mean X m i = (g.curve.area ((Design.scale X).next m i) -
      g.curve.area ((Design.scale X).mark m i)) / g.curve.area 1 * penalty X m i := by
  obtain ⟨a,b⟩ := (Design.scale X).range_mark m i
  obtain ⟨c,e,_⟩ := (Design.scale X).successor m i
  rw [mean,g.readEq ⟨a.trans c.le,e⟩,g.readEq ⟨a,b.le⟩,sub_div]

theorem meanShort (h : Budget p X B) (g : Measured X u₀ (B.W 0))
    (m : u₀.Models st d) (i : (Design.scale X).Mark) :
    Short (B.W 13) (mean X m i) := by
  rw [meanEq g m i]
  have total := g.areaBound (l:=5) (x:=1) (Bits.one.up (Nat.zero_le _))
  have q := shortDiv (shortSub (g.areaBound (nextWidth g m i))
    (g.areaBound (markWidth g m i))) total
  exact shortMul (q.up (B.mono (by decide))) (penaltyShort h g m i)

def meanExpr := (r "area"-r "before")/total (r "j") * Finite.penalty (r "j") (r "c")
def meanCmd := [areaTo (r "j") (r "startCell"),set "before" (r "area"),areaTo (r "j") (r "endCell"),
  put₂ "mean" (r "j") (r "c") meanExpr]
def meanKeys := ["before","2/mean"] ++ Slices.areaKeys

set_option maxHeartbeats 1500000 in
theorem meanRun (h : Budget p X B) (g : Measured X u₀ (B.W 0))
    (c : AtCell p X m₀ t j a)
    (stored : (cell a "2/penalty" j ((Design.scale X).markNumber t):ℝ) = penalty X m₀ t) :
    ∃ v, Front p meanCmd a v ∧ Same a v meanKeys ∧
      Writes j ((Design.scale X).markNumber t) a v ∧
      (cell v "2/mean" j ((Design.scale X).markNumber t):ℝ) = mean X m₀ t := by
  have width : Width g.curve (B.W 4) :=
    ⟨fun i _ => (g.width i).up (B.mono (by decide)),
     fun i _ => (g.height i).up (B.mono (by decide))⟩
  have idx := (c.valid.le.trans (Tariff.Finite.fits X).dim).trans h.digit
  have room := (roomSize B 4 g.len).trans (h.cap (by decide))
  have fuel := g.len.trans h.fuel
  obtain ⟨u,run,f,lo,ok⟩ := areaRun (p:=p) (e:=r "startCell") (g.reads c.data) width
    c.index c.left (markWidth g m₀ t) fuel room idx
  let v := u.set "before" (num u "area")
  have k : Same u v ["before"] := (Same.refl _).set (by decide) _
  have cv := (c.frame f (by decide)).frame k (by decide)
  obtain ⟨y,run',r',hi,_⟩ := areaRun (p:=p) (e:=r "endCell") (g.reads cv.data) width
    cv.index cv.right (nextWidth g m₀ t) fuel room idx
  have w : Same a y meanKeys := ((f.more (ys:=meanKeys) (by decide)).trans
    (k.more (by decide))).trans (r'.more (by decide))
  have cy := c.frame w (by decide)
  have value : (val y.mem meanExpr:ℝ) = mean X m₀ t := by
    change (((num y "area"-num y "before")/cell y "1/Z" ⌊num y "j"⌋₊ 0 *
      cell y "2/penalty" ⌊num y "j"⌋₊ ⌊num y "c"⌋₊:ℚ):ℝ) = _
    rw [cy.index,cy.loc,Nat.floor_natCast,Nat.floor_natCast,Rat.cast_mul,Rat.cast_div,
      Rat.cast_sub,hi,r'.num "before" (by decide),show num v "before"=num u "area" from rfl,
      lo,w.cell "2/penalty" (by decide),stored,cy.data.mass,meanEq g m₀ t,g.integral 1]
  obtain ⟨z,r,save⟩ := cy.put (s:="mean") (e:=meanExpr) h (by decide)
    value (meanShort h g m₀ t) (by decide)
  exact ⟨z,.cons run (.cons (.set rfl ok) (.cons run' (.cons r .nil))),
    w.trans (save.same.more (by decide)),
    (((preserve f (by decide) (by decide)).thenWrite (preserve k (by decide) (by decide))).thenWrite
      (preserve r' (by decide) (by decide))).thenWrite save.writes,save.value⟩

end FixedPoint.Online.Proof.Rational
