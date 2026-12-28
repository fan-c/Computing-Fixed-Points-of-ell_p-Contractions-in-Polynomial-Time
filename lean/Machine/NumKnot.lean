import Machine.NumShift

noncomputable section
namespace FixedPoint.Online.Proof.Slices
open One.Paper Bits.Signed Bits Cells Selection
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {c : Curve m} {x : ℝ}

def insertKeys := "1/m" :: (seekKeys ++ shiftNames)
def splitCode := block (openGap ++ [
  put₂ "edge" (r "ja") (r "pos") (r "cut"), put "m" (r "ja") (r "top"+1)])
def testCut := lt (r "cut") (edge (r "ja") (r "pos"))

theorem splitRun (data : Reads a j c) (axis : num a "ja" = j) (pos : num a "pos" = (i+1:ℕ))
    (cut : (num a "cut":ℝ) = x) (small : Short w x)
    (hi : i < m) (l : c.e i < x) (rgt : x < c.e (i+1))
    (width : Width c w) (room : w ≤ p.W) (size : m+1 ≤ p.W) (fuel : m ≤ p.K) :
    ∃ y, Runs p splitCode a y ∧ Keeps a y j insertKeys ∧ Reads y j (refineAt c i x hi l rgt) := by
  obtain ⟨v,go,z⟩ := shiftLoop data axis pos hi width room (Nat.le_of_succ_le size) fuel
  let b := v.write ⟨"2/edge",j,i+1,0⟩ (num a "cut")
  let y := b.write ⟨"1/m",j,0,0⟩ (m+1:ℕ)
  have ix := (z.frame.num "ja" (by decide)).trans axis
  have writeEdge : Runs p (put₂ "edge" (r "ja") (r "pos") (r "cut")) v b := by
    refine Runs.put ?_ ?_ rfl (z.frame.num _ (by decide)) (fits (cut.symm ▸ small) room)
    · rw [reg,ix,Nat.floor_natCast]
    · rw [reg,z.frame.num _ (by decide),pos,Nat.floor_natCast]
  have incM : Runs p (put "m" (r "ja") (r "top"+1)) b y := by
    refine Runs.put ?_ rfl rfl ?_ (fit_nat (p:=p) size)
    · change ⌊num v "ja"⌋₊ = _
      rw [ix,Nat.floor_natCast]
    change num v "top"+1 = _
    rw [z.top,Nat.cast_succ]
  refine ⟨y,(go.append (.cons writeEdge (.cons incM .nil))).blockRun,
    ((z.frame.more (by decide)).write (s:="2/edge") (by decide) _ _).write
      (by decide) _ _,⟨by simp [y,afterWrite],?_,?_⟩⟩
  · intro t ht
    change (cell y "2/edge" j t:ℝ) = newEdge c i x t
    simp only [y,b,afterWrite]
    by_cases e : t = i+1
    · subst t;simp [newEdge,cut]
    simp only [e,and_false,if_false]
    have val : (cell v "2/edge" j t:ℝ) = newEdge c i x t := by
      unfold newEdge
      split
      · exact z.edge _ (by omega)
      have old := z.pushed (t-1) (by omega) (by omega)
      rwa [Nat.sub_add_cancel (by omega)] at old
    simpa using val
  intro t ht
  change (cell y "2/u" j t:ℝ) = c.u (source i t)
  unfold source
  have val : (cell v "2/u" j t:ℝ) = c.u (if t ≤ i then t else t-1) := by
    split
    · exact z.height _ (by omega) (by omega)
    have old := z.raised (t-1) (by omega) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at old
  simpa [y,b,afterWrite] using val

structure Valid (c : Curve m) (u : Raw) (t w : ℕ) (M : Finset ℝ) : Prop where
  width : Width c w
  affine : c.rep u
  marks : ∀ i, 0 < i → i < m → c.e i ∈ M
  ht : ∀ i, i < m → ∃ k : ℕ, k ≤ t ∧ c.u i = 2^k

variable {raw : Raw} {M : Finset ℝ} {t : ℕ}

theorem insertPoint {axis value : E} (g : Reads a j c) (valid : Valid c raw t w M)
    (fuel : m ≤ p.K) (width : m+1 ≤ p.W) (room : w ≤ p.W)
    (axisEq : val a.mem axis = j) (roomJ : j ≤ p.W)
    (cut : (val (a.set "ja" j).mem value:ℝ) = x) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (mark : x ∈ M) (small : Short w x) :
    ∃ y n, ∃ d : Curve n, Runs p (insertKnot axis value) a y ∧ Keeps a y j insertKeys ∧
      Reads y j d ∧ n ≤ m+1 ∧ Valid d raw t w M ∧ d.knot x ∧ ∀ z, c.knot z → d.knot z := by
  obtain ⟨k,v,seek,f,hk,e,before⟩ := seekKnot g fuel (Nat.le_of_succ_le width) axisEq roomJ
    cut hx (small.up room)
  have data := g.frame f.frame (by decide)
  have same : Keeps a v j insertKeys :=
    (Keeps.fromSame f.frame (by decide)).more (by decide)
  have test : val v.mem testCut = 1 ↔ x < c.e k := by
    change (if num v "cut" < cell v "2/edge" ⌊num v "ja"⌋₊ ⌊num v "pos"⌋₊
      then (1:ℚ) else 0) = 1 ↔ _
    rw [f.axis,f.pos,Nat.floor_natCast,Nat.floor_natCast,← data.edge _ hk,← f.cut,Rat.cast_lt]
    simp
  rcases e.eq_or_lt with eq|lt
  · have skip : Runs p (onlyIf testCut splitCode) v v :=
      Walk.ifNo (test.not.mpr (by rw [eq];exact lt_irrefl _))
    exact ⟨v,m,c,(seek.append (.cons skip .nil)).blockRun,same,data,Nat.le_succ _,valid,
      ⟨k,hk,eq.symm⟩,fun _ z => z⟩
  cases k with
  | zero =>
    rw [c.first] at lt
    exact (hx.1.not_gt lt).elim
  | succ i =>
    have l := before _ (Nat.lt_succ_self i)
    obtain ⟨y,run,fr,d⟩ := splitRun data f.axis f.pos f.cut small hk l lt valid.width room width fuel
    have step : Runs p (onlyIf testCut splitCode) v y := Walk.ifYes (test.mpr lt) run
    refine ⟨y,_,_,(seek.append (.cons step .nil)).blockRun,same.trans fr,d,le_rfl,
      ⟨refine_width valid.width small hk l lt,refine_rep valid.affine hk l lt,
        refine_marks hk l lt valid.marks mark,?_⟩,refine_new hk l lt,fun _ => refine_old hk l lt⟩
    intro r hr
    exact valid.ht _ (source_lt hk hr)

end FixedPoint.Online.Proof.Slices
