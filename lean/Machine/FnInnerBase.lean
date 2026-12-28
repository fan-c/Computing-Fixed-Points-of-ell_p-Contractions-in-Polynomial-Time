import Machine.FnPick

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

def pickKeys := ["outer","1/chosen","3/readout"] ++ bookKeys
theorem Picked.copy {names : List String} (g : Picked p P level z ms q k₁ a) (f : Same a v names)
    (ok : ∀ s ∈ pickKeys, s ∉ names) : Picked p P level z ms q k₁ v :=
  ⟨bookCopy g.book f (fun s e => ok s (List.mem_append_right _ e)),g.room,
    (f.num _ (ok _ (by decide))).trans g.outer,g.size,
    fun d e l => (congrArg Rat.cast (f.heap _ (ok _ (by decide)) _ _ _)).trans (g.raw d e l),
    fun d => chosenCopy (g.keys d) f (ok _ (by decide)) (ok _ (by decide))⟩

theorem Picked.heap (g : Picked p P level z ms q k₁ a) (eq : a.mem.heap = v.mem.heap) :
    Picked p P level z ms q k₁ v := by
  have f (s i j k) : cube v s i j k = cube a s i j k := by unfold cube;rw [eq]
  exact ⟨bookLocal g.book eq,g.room,(f _ _ _ _).trans g.outer,g.size,
    fun d e l => (congrArg Rat.cast (f _ _ _ _)).trans (g.raw d e l),
    fun d => ⟨(f _ _ _ _).trans (g.keys d).1,(f _ _ _ _).trans (g.keys d).2⟩⟩

theorem Picked.const (g : Picked p P level z ms q k₁ a) : Constants p (rounded P p.x.snap) a :=
  g.book.base.full.1.1.constants

abbrev innerBox (p : Env S) [NeZero p.x.d] (P : Problem (Fin p.x.d)) (level : ℕ)
    (z : Bank (Design.scale (rounded P p.x.snap)) (n+1))
    (k : Fin p.x.d → Fin (scale (rounded P p.x.snap)).N) :=
  fine z.view (gameBoard p P level) k

def normalPart {J : Type} [Fintype J] [Nonempty J] [DecidableEq J] {X : Data J}
    {b : FixedPoint.State J} (w : View b) (k : J → Fin (scale X).N) (x g : J → ℝ) (d : J) :=
  leftPart (w.v (scale X) d (k d).castSucc) (x d) (g d) +
    rightPart (w.v (scale X) d (k d).succ) (x d) (g d)

structure Trials (p : Env S) [NeZero p.x.d] (P : Problem (Fin p.x.d)) (level : ℕ)
    (z : Bank (Design.scale (rounded P p.x.snap)) (n+1))
    (ms : List (boxGame p P level z).M) (q : View.Key (scale (rounded P p.x.snap)) → ℝ)
    (k : Fin p.x.d → Fin (scale (rounded P p.x.snap)).N)
    (ts : List (innerBox p P level z k).M) (v : Point S) : Prop where
  base : Picked p P level z ms q k v
  count : num v "numInner" = ts.length
  rows : ∀ (i : Fin ts.length) (d : Fin p.x.d), let m := ts.get i
    (cell v "2/face" i.val d.val:ℝ) =
      normalPart (X:=rounded P p.x.snap) z.view k m.x m.g d ∧
    Short ((boardWidth p P level).W 10) (cell v "2/face" i.val d.val)

def trialKeys := "2/face" :: "numInner" :: pickKeys

variable {ts : List (innerBox p P level z k₁).M}
theorem Trials.copy {names : List String} (g : Trials p P level z ms q k₁ ts a)
    (f : Same a v names) (ok : ∀ s ∈ trialKeys, s ∉ names) :
    Trials p P level z ms q k₁ ts v :=
  ⟨g.base.copy f (fun _ e => ok _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ e))),
    (f.num _ (ok _ (by decide))).trans g.count,fun i d => by
      rw [f.cell _ (ok _ (by decide))];exact g.rows i d⟩

theorem trialsLocal :
    Local (G:=innerBox p P level z k₁) (Trials p P level z ms q k₁) := by
  intro ts a v g eq
  have f (s i j) : cell v s i j = cell a s i j := by unfold Cells.cell;rw [eq]
  exact ⟨g.base.heap eq,(f _ _ _).trans g.count,fun i d => by rw [f];exact g.rows i d⟩

end FixedPoint.Online.Proof.Rational
