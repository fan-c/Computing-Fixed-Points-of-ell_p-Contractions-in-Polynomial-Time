import Machine.SimBandScan

noncomputable section
namespace FixedPoint.Online.Proof.Selection
open RatGame Cells
variable {S : Type} {p : Env S} {a u b : Point S} {i j e n : ℕ}
  {r₀ ζ : ℝ} (s : Scale r₀ ζ)
  {J : Type} {state : FixedPoint.State J} {d : J} {prof : Profile} (z : prof.Models state d)

def scratchM := ["c","best"]
def checkMark := both
  (lt (Finite.mark (r "j") (r "c")) (Finite.fine (r "j") (r "e")))
  (lt (Finite.mark (r "j") (r "best")) (Finite.mark (r "j") (r "c")))
def keepMark := onlyIf checkMark (set "best" (r "c"))
def storeMark := put₂ "tag" (r "j") (r "e") (r "best")
def oneMark := block [set "best" 0,times "c" (r "marks") keepMark,storeMark]

structure MarkData (j e : ℕ) (x : ℝ) (a : Point S) : Prop where
  axis : num a "j" = j
  loc : num a "e" = e
  len : num a "marks" = Fintype.card s.Mark
  values : ∀ k, (cell a "2/mark" j (s.markNumber k) : ℝ) = s.mark z k
  edge : (cell a "2/fine" j e : ℝ) = x

variable {s z} {x : ℝ}
def LiveMark (s : Scale r₀ ζ) (z : prof.Models state d) (x : ℝ) (k : s.Mark) :=
  s.mark z k < x ∨ s.mark z k = 0

theorem target_test {best : s.Mark} (live : LiveMark s z x best) (k : s.Mark) :
    s.target z x k < s.target z x best ↔ s.mark z k < x ∧ s.mark z best < s.mark z k := by
  have lb := (s.range_mark z k).1
  have hb := (s.range_mark z best).1
  unfold LiveMark at live
  unfold Scale.target
  split_ifs <;> constructor <;> intro h <;> first | constructor <;> grind | grind

theorem mark_case (data : MarkData s z j e x a) (frame : Same a u scratchM)
    (k best : s.Mark) (live : LiveMark s z x best) (h : num u "best" = s.markNumber best) :
    val (u.set "c" (s.markNumber k)).mem checkMark = 1 ↔ s.target z x k < s.target z x best := by
  let m := fun k => cell u "2/mark" ⌊num u "j"⌋₊ k
  let y := cell u "2/fine" ⌊num u "j"⌋₊ ⌊num u "e"⌋₊
  have v (t) : (m (s.markNumber t) : ℝ) = s.mark z t := by
    unfold m
    rw [frame.num _ (by decide),data.axis,Nat.floor_natCast,frame.cell _ (by decide),data.values]
  have w : (y:ℝ) = x := by
    unfold y
    rw [frame.num _ (by decide),frame.num _ (by decide),data.axis,data.loc,
        Nat.floor_natCast,Nat.floor_natCast,frame.cell _ (by decide),data.edge]
  change (if (if m ⌊(s.markNumber k:ℚ)⌋₊ < y then (1:ℚ) else 0) = 1 ∧
    (if m ⌊num u "best"⌋₊ < m ⌊(s.markNumber k:ℚ)⌋₊ then (1:ℚ) else 0) = 1
    then (1:ℚ) else 0) = 1 ↔ _
  rw [h,Nat.floor_natCast,Nat.floor_natCast,target_test live,← v k,← v best,← w]
  simp

def applyList (p : Env S) (i : ℕ) (l : List s.Mark) (u b : Point S) :=
  ∀ t, Path p (.iter "c" i l.length 1 keepMark::t) u t b

theorem mark_loop (data : MarkData s z j e x a) (width : Fintype.card s.Mark ≤ p.W)
    (l : List s.Mark) (i : ℕ) (ordered : ∀ j, ∀ h : j < l.length, s.markNumber l[j] = i+j)
    (u : Point S) (frame : Same a u scratchM) (best : s.Mark)
    (live : LiveMark s z x best) (h : num u "best" = s.markNumber best) :
    ∃ b, applyList (s:=s) p i l u b ∧ Same a b scratchM ∧
      num b "best" = s.markNumber (Scale.prefer (s.target z x) best l) := by
  induction l generalizing i u best with
  | nil => exact ⟨u,fun _ => .internal rfl rfl rfl .refl,frame,h⟩
  | cons k l ih =>
    have id : s.markNumber k = i := by simpa using ordered 0 (by simp)
    have tail (j : ℕ) (hj : j < l.length) : s.markNumber l[j] = i+1+j := by
      have g := ordered (j+1) (by simpa)
      simpa [Nat.add_assoc,Nat.add_comm 1] using g
    have flag := mark_case data frame k best live h
    rw [id] at flag
    let v := u.set "c" i
    have fr : Same a v scratchM := frame.set (by decide) _
    let win := if s.target z x k < s.target z x best then k else best
    have paid : ∃ w, Runs p keepMark v w ∧ Same a w scratchM ∧
        LiveMark s z x win ∧ num w "best" = s.markNumber win := by
      unfold win
      split
      · rename_i yes
        have short : i ≤ p.W := id ▸ (s.markAddress k).isLt.le.trans width
        refine ⟨v.set "best" i,Walk.ifYes (flag.mpr yes) (.set rfl (fit_nat short)),
          fr.set (by decide) _,.inl (((target_test live k).mp yes).1),?_⟩
        rw [id];rfl
      · rename_i no
        exact ⟨v,Walk.ifNo (mt flag.mp no),fr,live,h⟩
    obtain ⟨b,run,bf,ok,idx⟩ := paid
    obtain ⟨c,rest,cf,out⟩ := ih _ tail b bf win ok idx
    exact ⟨c,fun t => .internal (b:=v) rfl rfl rfl ((run _).join (rest t)),cf,out⟩


theorem selected (data : MarkData s z j e x a) (room : Fintype.card s.Mark ≤ p.K)
    (width : Fintype.card s.Mark ≤ p.W) :
    ∃ b, Runs p oneMark a b ∧ Same a b ("2/tag"::scratchM) ∧
      cell b "2/tag" j e = s.markNumber (s.chosen z x) ∧
      ∀ i k, (i ≠ j ∨ k ≠ e) → cell b "2/tag" i k = cell a "2/tag" i k := by
  let u := a.set "best" 0
  have fr : Same a u scratchM := (Same.refl a).set (by decide) _
  have ord (j : ℕ) (h : j < s.orderedMarks.length) : s.markNumber s.orderedMarks[j] = 0+j := by
    rw [s.markIndex h,zero_add]
  have start : LiveMark s z x s.initialMark := .inr (s.initialMark_zero z)
  have init : num u "best" = s.markNumber s.initialMark := by
    simp [u,Init.read_set,Scale.initialMark,Scale.markNumber]
  obtain ⟨b,steps,frame,win⟩ := mark_loop (p:=p) data width _ 0 ord u fr _ start init
  change num b "best" = s.markNumber (s.chosen z x) at win
  have loop : Runs p (times "c" (r "marks") keepMark) u b := by
    intro t
    have n : ⌊val u.mem (r "marks")⌋₊ = Fintype.card s.Mark := by
      rw [reg,fr.num _ (by decide),data.len,Nat.floor_natCast]
    have done := steps t
    rw [s.markCount] at done
    exact .internal (by simp only [Point.cursor,step,dispatch,times,n,if_pos room]) rfl rfl done
  have jv : ⌊val b.mem (r "j")⌋₊ = j := by
    rw [reg,frame.num _ (by decide),data.axis,Nat.floor_natCast]
  have ev : ⌊val b.mem (r "e")⌋₊ = e := by
    rw [reg,frame.num _ (by decide),data.loc,Nat.floor_natCast]
  let v := b.write ⟨"2/tag",j,e,0⟩ (s.markNumber (s.chosen z x))
  have short : s.markNumber (s.chosen z x) ≤ p.W := (s.markAddress _).isLt.le.trans width
  have done : Runs p storeMark b v := Runs.put jv ev rfl win (fit_nat short)
  refine ⟨v,.cons (.set (q:=0) rfl (fit_zero _)) (.cons loop (.cons done .skip)),
    ⟨frame.state,frame.past,frame.reply,?_⟩,?_,?_⟩
  · intro l h i k m
    simp only [List.mem_cons,not_or] at h
    simp [v,Point.write,push,fetch,beq_key,h.1,frame.heap l h.2]
  · simp [v,afterWrite]
  intro i k other
  unfold v
  rw [afterWrite,if_neg (by tauto)]
  exact frame.cell _ (by decide) _ _

def markScratch := ["e","2/tag","c","best"]

structure LabelsReady (s : Scale r₀ ζ) (z : prof.Models state d) (j : ℕ) (a : Point S) : Prop where
  axis : num a "j" = j
  count : num a "N" = s.N
  len : num a "marks" = Fintype.card s.Mark
  values : ∀ k, (cell a "2/mark" j (s.markNumber k) : ℝ) = s.mark z k
  edge : ∀ i : s.Edge, (cell a "2/fine" j i.val : ℝ) = s.edge z i

def tagAt (s : Scale r₀ ζ) (z : prof.Models state d) (i : s.Edge) :=
  s.markNumber (s.label z (s.edge z i) (s.inside z i)).val

structure MarkPrefix (s : Scale r₀ ζ) (z : prof.Models state d) (j : ℕ) (a : Point S)
    (n : ℕ) (u : Point S) : Prop where
  frame : Same a u markScratch
  other : ∀ i k, i ≠ j → cell u "2/tag" i k = cell a "2/tag" i k
  stored : ∀ i : s.Edge, i.val < n → cell u "2/tag" j i.val = tagAt s z i

theorem labels (ready : LabelsReady s z j a) (edges : s.N+1 ≤ p.K)
    (room : Fintype.card s.Mark ≤ p.K) (width : Fintype.card s.Mark ≤ p.W) :
    ∃ b, Runs p Finite.labels a b ∧ Same a b markScratch ∧
      (∀ i k, i ≠ j → cell b "2/tag" i k = cell a "2/tag" i k) ∧
      ∀ i : s.Edge, cell b "2/tag" j i.val = tagAt s z i := by
  have count : ⌊val a.mem (r "N"+1)⌋₊ = s.N+1 := by
    change ⌊num a "N"+1⌋₊ = _
    rw [ready.count,← Nat.cast_succ,Nat.floor_natCast]
  have init : MarkPrefix s z j a 0 a := ⟨.refl _,fun _ _ _ => rfl,by simp⟩
  have step (e : ℕ) (le : e < s.N+1) (u : Point S) (pre : MarkPrefix s z j a e u) :
      ∃ v, Runs p oneMark (u.set "e" e) v ∧ MarkPrefix s z j a (e+1) v := by
    let i : s.Edge := ⟨e,le⟩
    have fr : Same a (u.set "e" e) markScratch := pre.frame.set (by decide) _
    have data : MarkData s z j e (s.edge z i) (u.set "e" e) :=
      ⟨(fr.num _ (by decide)).trans ready.axis,rfl,(fr.num _ (by decide)).trans ready.len,
       fun k => by rw [fr.cell _ (by decide),ready.values],
       by rw [fr.cell _ (by decide)];exact ready.edge i⟩
    obtain ⟨v,run,f,id,keep⟩ := selected (p:=p) data room width
    refine ⟨v,run,⟨fr.trans ⟨f.state,f.past,f.reply,?_⟩,?_,?_⟩⟩
    · intro s h
      exact f.heap _ (fun g => h (List.mem_cons_of_mem _ g))
    · intro l k h
      rw [keep l k (.inl h)]
      rw [afterSet,if_neg (by simp),pre.other _ _ h]
    intro l h
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h|h
    · rw [keep j _ (.inr h.ne)]
      rw [afterSet,if_neg (by simp),pre.stored _ h]
    · have eql : l = i := Fin.ext h
      subst l
      exact id
  obtain ⟨b,run,out⟩ := iterate (p:=p) (s:="e") (R:=MarkPrefix s z j a) count edges init step
  exact ⟨b,run,out.frame,out.other,fun i => out.stored i i.isLt⟩

end FixedPoint.Online.Proof.Selection
