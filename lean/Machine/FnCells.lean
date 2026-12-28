import Machine.FnMean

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

structure CellData (X : Data J) (m : u₀.Models st d) (j : ℕ)
    (t : (Design.scale X).Mark) (a : Point S) : Prop where
  upper : (cell a "2/upper" j ((Design.scale X).markNumber t):ℝ) = (Design.scale X).next m t
  cap : (cell a "2/cap" j ((Design.scale X).markNumber t):ℝ) = capVal X m t
  penalty : (cell a "2/penalty" j ((Design.scale X).markNumber t):ℝ) = Rational.penalty X m t
  mean : (cell a "2/mean" j ((Design.scale X).markNumber t):ℝ) = Rational.mean X m t

theorem CellData.carry (g : CellData X m₀ j t a)
    (keep : ∀ s ∈ prices, cell v s j ((Design.scale X).markNumber t) =
      cell a s j ((Design.scale X).markNumber t)) :
    CellData X m₀ j t v :=
  ⟨by rw [keep _ (by decide),g.upper],by rw [keep _ (by decide),g.cap],
    by rw [keep _ (by decide),g.penalty],by rw [keep _ (by decide),g.mean]⟩

def cellBody := block (searchCmd ++ [put₂ "upper" (r "j") (r "c") (r "endCell")] ++ priceCmd ++ meanCmd)

set_option maxHeartbeats 1500000 in
theorem cellRun (h : Budget p X B) (g : Measured X u₀ (B.W 0))
    (c : Current p X u₀ j a) (rdy : LabelsReady (Design.scale X) m₀ j a)
    (med : (cell a "1/med" j 0:ℝ) = Scale.median m₀)
    (idx : num a "c" = (Design.scale X).markNumber t) :
    ∃ v, Runs p cellBody a v ∧ Writes j ((Design.scale X).markNumber t) a v ∧
      CellData X m₀ j t v := by
  obtain ⟨u,scan,f,l,r'⟩ := successorRun h g rdy idx
  have first : AtCell p X m₀ t j u :=
    ⟨c.carry f (by decide),(f.num _ (by decide)).trans idx,by rw [f.cell _ (by decide),med],l,r'⟩
  obtain ⟨v,up,k⟩ := first.put (s:="upper") (e:=r "endCell") h (by decide)
    r' (nextWidth g m₀ t) (by decide)
  have second := first.frame k.same (by decide)
  obtain ⟨y,run,fr,w,x,z⟩ := pricesRun h g second
  obtain ⟨o,end',fr',w',m⟩ := meanRun h g (second.frame fr (by decide)) z
  refine ⟨o,(((scan.append (.cons up .nil)).append run).append end').blockRun,
    (((preserve f (by decide) (by decide)).thenWrite k.writes).thenWrite w).thenWrite w',
    ?_,?_,?_,m⟩
  · rw [fr'.cell _ (by decide),fr.cell _ (by decide)];exact k.value
  · rw [fr'.cell _ (by decide),x]
  · rw [fr'.cell _ (by decide),z]

structure CellsReady (X : Data J) (m : u₀.Models st d) (j i : ℕ) (a v : Point S) : Prop where
  same : Same a v work
  keep : ∀ s ∈ prices, ∀ l k, l ≠ j → cell v s l k = cell a s l k
  done : ∀ t : (Design.scale X).Mark, (Design.scale X).markNumber t < i → CellData X m j t v

theorem copyLabels {names : List String} (rdy : LabelsReady (Design.scale X) m₀ j a)
    (f : Same a v names) (ok : ∀ s ∈ ["j","N","marks","2/mark","2/fine"], s ∉ names) :
    LabelsReady (Design.scale X) m₀ j v :=
  ⟨(f.num _ (ok _ (by decide))).trans rdy.axis,(f.num _ (ok _ (by decide))).trans rdy.count,
    (f.num _ (ok _ (by decide))).trans rdy.len,fun t => by rw [f.cell _ (ok _ (by decide)),rdy.values],
    fun t => by rw [f.cell _ (ok _ (by decide)),rdy.edge]⟩

set_option maxHeartbeats 1400000 in
theorem cellsRun (h : Budget p X B) (g : Measured X u₀ (B.W 0))
    (c : Current p X u₀ j a) (rdy : LabelsReady (Design.scale X) m₀ j a)
    (med : (cell a "1/med" j 0:ℝ) = Scale.median m₀) :
    ∃ v, Runs p Finite.coarseCells a v ∧ CellsReady X m₀ j (marks X) a v := by
  have len : ⌊val a.mem (r "marks")⌋₊ = marks X := by rw [reg,c.c.marks,Nat.floor_natCast]
  have init : CellsReady X m₀ j 0 a a := ⟨.refl _,fun _ _ _ _ _ => rfl,by simp⟩
  have step (i) (hi : i < marks X) (u : Point S) (g₀ : CellsReady X m₀ j i a u) :
      ∃ v, Runs p cellBody (u.set "c" i) v ∧ CellsReady X m₀ j (i+1) a v := by
    obtain ⟨t,idx⟩ := markAt X hi
    let z := u.set "c" i
    have fr : Same a z work := g₀.same.set (by decide) _
    have loc : num z "c" = (Design.scale X).markNumber t := by rw [idx];rfl
    obtain ⟨v,run,w,d⟩ := cellRun h g (c.carry fr (by decide)) (copyLabels rdy fr (by decide))
      (by rw [fr.cell _ (by decide),med]) loc
    have raw : Same u z ["c"] := (Same.refl _).set (by decide) _
    have clean : Writes j ((Design.scale X).markNumber t) u v :=
      (preserve raw (by decide) (by decide)).thenWrite w
    refine ⟨v,run,fr.trans w.same,?_,?_⟩
    · intro s e l k ne
      rw [clean.other _ e _ _ (Or.inl ne),g₀.keep _ e l k ne]
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with l|l
    · exact (g₀.done k l).carry (fun s e => clean.other s e _ _ (Or.inr (by omega)))
    · rw [markInject X (l.trans idx.symm)];exact d
  exact iterate (p:=p) (s:="c") (R:=fun i => CellsReady X m₀ j i a) len
    ((Tariff.Finite.fits X).marks.trans h.fuel) init step

end FixedPoint.Online.Proof.Rational
