import Machine.NumRank

noncomputable section
namespace FixedPoint.Online.Proof.Walk
open One One.Paper Bits.Signed Tariff.Signed.Tape Cells Selection Bits Check
variable {S : Type} {p : Env S} [NeZero p.x.d] {P : One.Input (Fin p.x.d)}
  {w : Fin p.x.d → Raw} {a v : Point S} {t level : ℕ}

def tx (B : ℕ) (snap : Bool) (x : ℚ) := if snap then nearest B x else x

omit [NeZero p.x.d] in
theorem transmit {i : E} {k B : ℕ} {snap : Bool} {q : ℚ}
    (addr : ⌊val a.mem i⌋₊ = k) (mode : num a "snap" = if snap then 1 else 0)
    (grid : num a "grid" = 2^B) (v : num a "inv" = q)
    (cube : (q:ℝ) ∈ Set.Icc (0:ℝ) 1) (fit : bitsOK p.W q) (cap : B ≤ p.W) :
    Runs p (sendPoint i (r "inv")) a (a.write ⟨"1/wire",k,0,0⟩ (tx B snap q)) := by
  cases snap with
  | false =>
    have no : val a.mem (r "snap") ≠ 1 := by simp [reg,mode]
    have z : Runs p (send i (r "inv")) a (a.write ⟨"1/wire",k,0,0⟩ q) :=
      Runs.put addr rfl rfl v fit
    exact fun t => .internal (by simp [Point.cursor,step,dispatch,sendPoint,no]) rfl rfl (z t)
  | true =>
    have yes : val a.mem (r "snap") = 1 := mode
    have ok : bitsOK p.W (nearest B q) := by
      apply fits _ cap
      rw [nearest_cast]
      have e := Grid.spec B cube
      exact Bits.dyadic e.1 e.2.2
    have z : Runs p (send i (snapAt (r "inv"))) a (a.write ⟨"1/wire",k,0,0⟩ (nearest B q)) := by
      refine Runs.put addr rfl rfl ?_ ok
      rw [snap_exact (show val a.mem (r "grid") = 2^B from grid),reg,v]
    exact fun t => .internal (by simp [Point.cursor,step,dispatch,sendPoint,yes]) rfl rfl (z t)

def siteKeys := ["j","logical","1/wire","2/x"] ++ Slices.scratch
def sampleCode (row name : String) := block [
    set "logical" (Online.clip (r "h"*at₂ name (r row) (r "j"))),
    rankCode,put₂ "x" (r row) (r "j") (r "inv"),sendPoint (r "j"+1) (r "inv")]

structure Writing (p : Env S) [NeZero p.x.d] (P : One.Input (Fin p.x.d))
    (a : Point S) (k : ℕ) (x : Fin p.x.d → ℝ) (n : ℕ) (v : Point S) : Prop where
  same : Same a v siteKeys
  other : ∀ i, i ≠ k → ∀ j, cell v "2/x" i j = cell a "2/x" i j
  first : cell v "1/wire" 0 0 = (plan P).bits
  points : ∀ j : Fin p.x.d, j.val < n → (cell v "2/x" k j.val:ℝ) = x j ∧
    cell v "1/wire" (j.val+1) 0 = tx (plan P).bits p.x.snap (cell v "2/x" k j.val)

variable {j : Fin p.x.d} {z : Fin p.x.d → ℝ} {k : ℕ} {row name : String}

theorem logical (size : Fits (p:=p) P level) (h : Header p P t w v)
    (lat : (plan P).lattice z) (index : num v row = k) (axis : num v "j" = j.val)
    (data : (cell v ("2/"++name) k j.val:ℝ)*(plan P).h = z j) :
    ∃ q : ℚ, Runs p (set "logical" (Online.clip (r "h"*at₂ name (r row) (r "j"))))
      v (v.set "logical" q) ∧ (q:ℝ) = One.clip z j := by
  let y := num v "h" * cell v ("2/"++name) k j.val
  let q := max 0 (min 1 y)
  have e : (q:ℝ) = One.clip z j := by
    unfold q y
    rw [Rat.cast_max,Rat.cast_min,Rat.cast_zero,Rat.cast_one,Rat.cast_mul,h.spacing,
      mul_comm,data]
    rfl
  have sw := seedBound p P level
  unfold seedSize at sw
  have ok : bitsOK p.W q := by
    apply fits (n:=(scaleD p P level).W 0) _ (size.high (by decide))
    rw [e]
    exact (clipBound lat j).up (by omega)
  refine ⟨q,Runs.set ?_ ok,e⟩
  change max 0 (min 1 (num v "h" * cell v ("2/"++name) ⌊num v row⌋₊ ⌊num v "j"⌋₊)) = _
  rw [index,axis,Nat.floor_natCast,Nat.floor_natCast]

theorem cleanSite : ∀ s ∈ headKeys, s ∉ siteKeys := by decide

theorem atSite (size : Fits (p:=p) P level) (s : Stock P w t)
    (h : Header p P t w a) (lat : (plan P).lattice z)
    (rowKey : row ∉ siteKeys) (dataKey : ("2/"++name) ∉ siteKeys)
    (index : num a row = k)
    (data : ∀ j : Fin p.x.d, (cell a ("2/"++name) k j.val:ℝ)*(plan P).h = z j)
    (wait : Writing p P a k (physical (mode w) z) j.val v) :
    ∃ y, Runs p (sampleCode row name) (v.set "j" j.val) y ∧
      Writing p P a k (physical (mode w) z) (j.val+1) y := by
  let u := v.set "j" j.val
  have fr : Same a u siteKeys := wait.same.set (by decide) _
  have rowU := (fr.num _ rowKey).trans index
  have inU := data j
  rw [← fr.cell _ dataKey] at inU
  obtain ⟨q,step,lo⟩ := logical size (h.frame fr cleanSite) lat rowU
    (show num u "j" = j.val from rfl) inU
  let d := u.set "logical" q
  have fd : Same a d siteKeys := fr.set (by decide) _
  obtain ⟨o,inv,save,eq⟩ := invertRank size s (h.frame fd cleanSite) lat
    (j:=j) (by rfl) lo
  have ko : Same a o siteKeys := fd.trans (save.more (by decide))
  let x := num o "inv"
  let y := o.write ⟨"2/x",k,j.val,0⟩ x
  have short : bitsOK p.W x := by
    apply fits _ (covers size).2.2.2.2
    rw [show (x:ℝ) = _ from eq]
    exact locationBound s lat j
  have col : num o "j" = j.val := save.num _ (by decide)
  have addr : num o row = k := (ko.num _ rowKey).trans index
  have write : Runs p (put₂ "x" (r row) (r "j") (r "inv")) o y := by
    refine Runs.put ?_ ?_ rfl rfl short
    · rw [reg,addr,Nat.floor_natCast]
    · rw [reg,col,Nat.floor_natCast]
  let b := y.write ⟨"1/wire",j.val+1,0,0⟩ (tx (plan P).bits p.x.snap x)
  have ky : Same a y siteKeys := ko.write (by decide) _ _ _
  have hd := h.frame ky cleanSite
  have send : Runs p (sendPoint (r "j"+1) (r "inv")) y b := by
    refine transmit ?_ hd.mode hd.grid rfl ?_ short (covers size).2.2.2.1
    · change ⌊num o "j"+1⌋₊ = _
      rw [col,← Nat.cast_succ,Nat.floor_natCast]
    · rw [show (x:ℝ) = _ from eq];exact physical_cube _ _ _
  have earlier (s : String) (hs : s ∉ Slices.scratch) (ns : s ≠ "logical") (nj : s ≠ "j")
      (i l : ℕ) : cell o s i l = cell v s i l := by
    rw [save.cell _ hs]
    simp [d,u,afterSet,ns,nj]
  refine ⟨b,.cons step (.cons inv (.cons write (.cons send .skip))),
    ky.write (by decide) _ _ _,?_,?_,?_⟩
  · intro i ne l
    simp [b,y,afterWrite,ne,earlier "2/x" (by decide) (by decide) (by decide),wait.other i ne]
  · simp [b,y,afterWrite,earlier "1/wire" (by decide) (by decide) (by decide),wait.first]
  · intro l hl
    by_cases eqj : l.val = j.val
    · have jj := Fin.ext eqj
      subst l
      simp [b,y,afterWrite,x,eq]
    have prev := wait.points l (by omega)
    simp only [b,y,afterWrite]
    simp [eqj,earlier "2/x" (by decide) (by decide) (by decide),
      earlier "1/wire" (by decide) (by decide) (by decide),prev.1,prev.2]

end FixedPoint.Online.Proof.Walk
