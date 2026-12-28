import Machine.FnInverse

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

structure Current (p : Env S) (X : Data J) (u₀ : Profile) (j : ℕ) (a : Point S) : Prop where
  c : Constants p X a
  data : Axis a j u₀
  index : num a "j" = j
  valid : j < Fintype.card J

theorem Current.carry {keys' : List String} (g : Current p X u₀ j a)
    (f : Same a v keys') (ok : ∀ s ∈ keys++axisNames++["j","1/gap"], s ∉ keys') :
    Current p X u₀ j v := by
  refine ⟨g.c.frame f (fun s e => ok _ ?_) (ok _ (by decide)),
    g.data.frame f (fun s e => ok _ ?_), (f.num _ (ok _ (by decide))).trans g.index, g.valid⟩
  · exact List.mem_append_left _ (List.mem_append_left _ e)
  · exact List.mem_append_left _ (List.mem_append_right _ e)

def medianCmd := [invert (r "j") (1/2) 0,put "med" (r "j") (r "inv")]
def medianKeys := "1/med" :: Slices.scratch

theorem medianRun (h : Budget p X B) (g : Measured X u₀ (B.W 0)) (m : u₀.Models st d)
    (rdy : Current p X u₀ j a) :
    ∃ v, Front p medianCmd a v ∧ Same a v medianKeys ∧
      (∀ i, i ≠ j → cell v "1/med" i 0 = cell a "1/med" i 0) ∧
      (cell v "1/med" j 0:ℝ) = Scale.median m := by
  have z := m.median.property
  have u : On (Game.base X) (st.cdf d m.median.val) := by rw [z.2];exact Game.base_median X
  obtain ⟨v,run,f,y⟩ := invertRun (e:=1/2) h g m rdy.data rdy.index rdy.valid z.1 u (by
    rw [z.2];change ((1/2:ℚ):ℝ) = _;push_cast;rfl)
  have idx : ⌊val v.mem (r "j")⌋₊ = j := by
    rw [reg,f.num _ (by decide),rdy.index,Nat.floor_natCast]
  have ok := store (h.cap (by decide)) (g.inverse m _ z.1 u) y
  refine ⟨v.write ⟨"1/med",j,0,0⟩ (num v "inv"),.cons run
    (.cons (.put idx rfl rfl rfl ok) .nil),(f.more (by decide)).write (by decide) _ _ _,?_,?_⟩
  · intro i ne;simp [afterWrite,ne,f.cell "1/med" (by decide)]
  · rw [afterWrite,if_pos (by simp)];exact y

def fineCmd := block [invert (r "j") ((r "e")/(r "N")) 0,put₂ "fine" (r "j") (r "e") (r "inv")]
def fineKeys := "e" :: "2/fine" :: Slices.scratch

structure Fine (X : Data J) (m : u₀.Models st d) (a : Point S) (j i : ℕ) (v : Point S) : Prop where
  same : Same a v fineKeys
  other : ∀ l k, l ≠ j → cell v "2/fine" l k = cell a "2/fine" l k
  values : ∀ t : (Design.scale X).Edge, t.val < i →
    (cell v "2/fine" j t.val:ℝ) = (Design.scale X).edge m t

set_option maxHeartbeats 1400000 in
theorem fineRun (h : Budget p X B) (g : Measured X u₀ (B.W 0)) (m : u₀.Models st d)
    (rdy : Current p X u₀ j a) :
    ∃ v, Runs p (times "e" (r "N"+1) fineCmd) a v ∧ Fine X m a j ((Design.scale X).N+1) v := by
  let s := Design.scale X
  have len : ⌊val a.mem (r "N"+1)⌋₊ = s.N+1 := by
    change ⌊num a "N"+1⌋₊ = _
    rw [rdy.c.countN,← Nat.cast_succ,Nat.floor_natCast]
  have init : Fine X m a j 0 a := ⟨.refl _,fun _ _ _ => rfl,by simp⟩
  have fuel := (Tariff.Finite.fits X).edges.trans h.fuel
  apply iterate (p:=p) (R:=Fine X m a j) len fuel init
  intro i hi u pre
  let t : s.Edge := ⟨i,hi⟩
  let v := u.set "e" i
  have fr : Same a v fineKeys := pre.same.set (by decide) _
  have now := rdy.carry fr (by decide)
  have e : st.cdf d (s.edge m t) = i/(s.N:ℝ) :=
    (m.edgeAt s.pos i (Nat.le_of_lt_succ hi)).property.2
  have on : On (Game.base X) (st.cdf d (s.edge m t)) := by rw [e];exact Game.base_fine X i
  have z := s.inside m t
  obtain ⟨w,run,f,y⟩ := invertRun (e:=r "e"/r "N") h g m now.data now.index now.valid z on (by
    change (((i:ℚ)/num v "N":ℚ):ℝ) = _
    rw [Rat.cast_div,now.c.countN,Rat.cast_natCast,Rat.cast_natCast,e])
  have idx : ⌊val w.mem (r "j")⌋₊ = j := by rw [reg,f.num _ (by decide),now.index,Nat.floor_natCast]
  have pos : ⌊val w.mem (r "e")⌋₊ = i := by
    rw [reg,f.num _ (by decide),show num v "e" = i from rfl,Nat.floor_natCast]
  have ok := store (h.cap (by decide)) (g.inverse m _ z on) y
  refine ⟨w.write ⟨"2/fine",j,i,0⟩ (num w "inv"),run.cons
    (.cons (.put idx pos rfl rfl ok) .skip),(fr.trans (f.more (by decide))).write (by decide) _ _ _,
    ?_,?_⟩
  · intro l k ne
    rw [afterWrite,if_neg (by simp [ne]),f.cell "2/fine" (by decide)]
    simp [v,afterSet,pre.other l k ne]
  intro k hk
  rcases Nat.lt_succ_iff_lt_or_eq.mp hk with l|l
  · rw [afterWrite,if_neg (by simp [l.ne]),f.cell "2/fine" (by decide)]
    simp [v,afterSet,pre.values k l]
  · have id : k=t := Fin.ext l
    subst k
    rw [afterWrite,if_pos (by simp [t])]
    exact y

end FixedPoint.Online.Proof.Rational
