import Machine.FnRaw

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

def coarseCmd := block [invert (r "j") (r "e"/r "R") 0,Finite.rawMark (r "e") (r "inv")]
def coarseKeys := "e" :: "2/mark" :: Slices.scratch

def coarseRaw (X : Data J) (m : u₀.Models st d) (i : Fin ⌈1/(Design.scale X).ρ⌉₊) :=
  (Design.scale X).raw m (.inl i)

structure Coarse (X : Data J) (m : u₀.Models st d) (a : Point S) (j i : ℕ) (v : Point S) : Prop where
  same : Same a v coarseKeys
  other : ∀ l k, l ≠ j → cell v "2/mark" l k = cell a "2/mark" l k
  values : ∀ t : Fin ⌈1/(Design.scale X).ρ⌉₊, t.val < i →
    (cell v "2/mark" j t.val:ℝ) = cleanMark (coarseRaw X m t)

theorem coarseFacts (X : Data J) (m : u₀.Models st d) (t : Fin ⌈1/(Design.scale X).ρ⌉₊) :
    coarseRaw X m t ∈ Set.Icc (0:ℝ) 1 ∧
    st.cdf d (coarseRaw X m t) = t.val*(Design.scale X).ρ := by
  simp only [coarseRaw,Scale.raw]
  exact (Profile.Models.quantile ..).property

set_option maxHeartbeats 1100000 in
theorem coarseRun (h : Budget p X B) (g : Measured X u₀ (B.W 0)) (m : u₀.Models st d)
    (rdy : Current p X u₀ j a) :
    ∃ v, Runs p (times "e" (r "R") coarseCmd) a v ∧ Coarse X m a j (Design.R X) v := by
  let s := Design.scale X
  have len : ⌊val a.mem (r "R")⌋₊ = Design.R X := by
    rw [reg,rdy.c.scale,Nat.floor_natCast]
  have init : Coarse X m a j 0 a := ⟨.refl _,fun _ _ _ => rfl,by simp⟩
  apply iterate (p:=p) (R:=Coarse X m a j) len ((Game.rb X).trans h.fuel) init
  intro i hi u pre
  let t : Fin ⌈1/s.ρ⌉₊ := ⟨i,by rw [coarseCount];exact hi⟩
  let v := u.set "e" i
  have fr : Same a v coarseKeys := pre.same.set (by decide) _
  have now := rdy.carry fr (by decide)
  obtain ⟨inside,e⟩ := coarseFacts X m t
  have on : On (Game.base X) (st.cdf d (coarseRaw X m t)) := by
    rw [e];exact Game.base_coarse X _
  obtain ⟨w,run,f,y⟩ := invertRun (e:=r "e"/r "R") h g m now.data now.index now.valid inside on (by
    change (((i:ℚ)/num v "R":ℚ):ℝ) = _
    rw [Rat.cast_div,now.c.scale,Rat.cast_natCast,Rat.cast_natCast,e,div_eq_mul_one_div];rfl)
  have idx : num w "j" = j := (f.num _ (by decide)).trans now.index
  have loc : val w.mem (r "e") = i := (f.num _ (by decide)).trans (show num v "e" = i from rfl)
  obtain ⟨o,rw',save⟩ := rawWrite (idx:=r "e") (e:=r "inv") idx loc y
    (g.inverse m _ inside on) (h.cap (by decide))
  refine ⟨o,run.cons (rw'.cons .skip),(fr.trans (f.more (by decide))).trans
    (save.frame.more (by decide)),?_,?_⟩
  · intro l k ne
    rw [save.keep l k (Or.inl ne),f.cell "2/mark" (by decide)]
    simp [v,afterSet,pre.other l k ne]
  intro k hk
  rcases Nat.lt_succ_iff_lt_or_eq.mp hk with l|l
  · rw [save.keep j _ (Or.inr l.ne),f.cell "2/mark" (by decide)]
    simp [v,afterSet,pre.values k l]
  · have id : k=t := Fin.ext l
    subst k;exact save.value

end FixedPoint.Online.Proof.Rational
