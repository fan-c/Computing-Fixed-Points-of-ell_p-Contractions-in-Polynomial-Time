import Machine.FnOpening

noncomputable section
namespace FixedPoint.Online.Proof.Rational
open Bits Cells Selection RatGame
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {b : Tariff.Size} {D : Band b} {x y r₀ : ℝ}

open Design
variable {D : ℕ} [NeZero D] {X : Data (Fin D)} {B : Band (Tariff.Finite.capacity X)}
  {b₀ : FixedPoint.State (Fin D)} {w₀ : View b₀} {d : Fin D} {t : (Design.scale X).Mark}
  {l : Hyp (Fin D)}

open Games Dialog

def loc (X : Data (Fin D)) (d : Fin D) (t : (scale X).Mark) (k : (scale X).shape.Key) :=
  (d.val*marks X+(scale X).markNumber t)*Design.S X+keyPos (scale X).shape k

def adjEdge {n : ℕ} (k : Fin n) (side : Bool) : Fin (n+1) := if side then k.succ else k.castSucc

structure StoredMove (X : Data (Fin D)) (B : Band (Tariff.Finite.capacity X)) (w : View b₀)
    (v : Point S) (i : ℕ) (m : w.Move (scale X)) : Prop where
  label : cell v "1/label" i 0 = hypNum m.label
  key : ∀ d : Fin D, cell v "2/key" i d.val = (m.index d).val
  coef : ∀ (d : Fin D) (s : Bool), (cube v "3/coef" i d.val (if s then 1 else 0):ℝ) =
    m.info.c d (adjEdge (m.index d) s)
  offset : (cell v "1/intercept" i 0:ℝ) = (w.rows (scale X)).c m
  slope : ∀ d t k, (cell v "2/slope" i (loc X d t k):ℝ) = w.axisSlope (scale X) m (d,t,k)
  coeffWidth : ∀ d e, Short (B.W 12) (m.info.c d e)
  offsetWidth : Short (B.W 13) ((w.rows (scale X)).c m)
  slopeWidth : ∀ j, Short (B.W 13) (w.axisSlope (scale X) m j)

def savedKeys := ["1/label","2/key","3/coef","1/intercept","2/slope"]
theorem StoredMove.copy {m : w₀.Move (scale X)} (g : StoredMove X B w₀ a i m)
    (f : ∀ s ∈ savedKeys, ∀ j k, cube v s i j k = cube a s i j k) :
    StoredMove X B w₀ v i m :=
  ⟨(f _ (by decide) _ _).trans g.label,fun d => (f _ (by decide) _ _).trans (g.key d),
    fun d s => (congrArg Rat.cast (f _ (by decide) _ _)).trans (g.coef d s),
    (congrArg Rat.cast (f _ (by decide) _ _)).trans g.offset,
    fun d t k => (congrArg Rat.cast (f _ (by decide) _ _)).trans (g.slope d t k),
    g.coeffWidth,g.offsetWidth,g.slopeWidth⟩

variable [NeZero p.x.d] {P : Problem (Fin p.x.d)} {level : ℕ}
  {z : Bank (Design.scale (rounded P p.x.snap)) (n+1)}

structure Book (p : Env S) [NeZero p.x.d] (P : Problem (Fin p.x.d)) (level : ℕ)
    (z : Bank (Design.scale (rounded P p.x.snap)) (n+1))
    (ms : List (boxGame p P level z).M) (v : Point S) : Prop where
  base : Opened p P level z v
  count : num v "numOuter" = ms.length
  rows : ∀ i : Fin ms.length, StoredMove (rounded P p.x.snap) (boardWidth p P level) z.view v i.val (ms.get i)

def bookKeys := "numOuter" :: (savedKeys ++ openKeys)

theorem bookCopy {names : List String} {ms : List (boxGame p P level z).M}
    (g : Book p P level z ms a) (f : Same a v names)
    (ok : ∀ s ∈ bookKeys, s ∉ names) : Book p P level z ms v :=
  ⟨g.base.copy f (fun s e => ok s (List.mem_cons_of_mem _ (List.mem_append_right _ e))),
    (f.num _ (ok _ (by decide))).trans g.count,
    fun i => (g.rows i).copy (fun s e _ _ => f.heap _ (ok s
      (List.mem_cons_of_mem _ (List.mem_append_left _ e))) _ _ _)⟩

theorem bookLocal : Local (G:=boxGame p P level z) (Book p P level z) := by
  intro ms a b g heap
  have f (s i j k) : cube b s i j k = cube a s i j k := by unfold cube;rw [heap]
  have c (s i j) : cell b s i j = cell a s i j := f _ _ _ _
  have r (s) : num b s = num a s := f _ _ _ _
  have root := g.base.full.1.1
  have ax : Axes p P level (n+1) z b := by
    refine ⟨root.constants.copy (fun s _ => r s) (fun _ => c _ _ _),
      ⟨(r _).trans root.table.half,?_,root.table.bits⟩,?_⟩
    · intro D t
      unfold Selection.left Selection.right
      simp only [c]
      exact root.table.edges D t
    intro j
    have y := root.data j
    exact ⟨by rw [c,y.count],fun i h => by rw [c,y.edge i h],
      fun i h => by rw [c,y.height i h],by rw [c,y.mass]⟩
  have all : Full p P level n z b :=
    ⟨⟨ax,fun j => (g.base.full.1.2 j).copy (fun s _ _ _ => c s _ _)⟩,
      fun j e => featureCopy (g.base.full.2 j e) (fun _ => f _ _ _ _)⟩
  exact ⟨⟨all,fun l d t => ⟨(congrArg Rat.cast (f _ _ _ _)).trans (g.base.faces l d t).1,
    (congrArg Rat.cast (f _ _ _ _)).trans (g.base.faces l d t).2⟩⟩,(r _).trans g.count,
    fun i => (g.rows i).copy (fun s _ _ _ => f s _ _ _)⟩

end FixedPoint.Online.Proof.Rational
