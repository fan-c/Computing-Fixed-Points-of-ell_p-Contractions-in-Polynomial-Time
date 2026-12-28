import Machine.SimCells

namespace FixedPoint.Online.Proof.Cells
variable {S : Type} {p : Env S} {a b : Point S} {d n i : ℕ} {x : ℕ → ℚ}

def store (col e : E) := put₂ "old" col (r "j") e
def entry := Signed.candidate (r "a") (r "j")

theorem row {col e : E}
    (small : d ≤ p.K) (dim : num a "d" = d)
    (eval : ∀ b, CopyEq n a b → ∀ j, j < d →
      ⌊val (b.set "j" j).mem col⌋₊ = n ∧ val (b.set "j" j).mem e = x j)
    (fit : ∀ j, j < d → bitsOK p.W (x j)) :
    ∃ v, Runs p (times "j" (r "d") (store col e)) a v ∧
      CopyEq n a v ∧ ∀ j, j < d → old v n j = x j := by
  let R (k : ℕ) (b : Point S) := CopyEq n a b ∧ ∀ j, j < k → old b n j = x j
  have count : ⌊val a.mem (r "d")⌋₊ = d := by rw [reg,dim,Nat.floor_natCast]
  apply iterate (R:=R) count small ⟨.refl _,by simp⟩
  rintro j hj u ⟨z,h⟩
  obtain ⟨ad,value⟩ := eval u z j hj
  have id : ⌊val (u.set "j" j).mem (r "j")⌋₊ = j := by
    change ⌊(j:ℚ)⌋₊ = _;rw [Nat.floor_natCast]
  refine ⟨saveCell u n j (x j),Runs.put ad id rfl value (fit _ hj),z.grow,?_⟩
  intro l hl
  rw [old_saved]
  split
  · subst l;rfl
  · exact h _ (by omega)

theorem move (small : d ≤ p.K) (dim : num a "d" = d) (size : num a "size" = n)
    (index : num a "a" = i) (fit : ∀ j, j < d → bitsOK p.W (cand a i j)) :
    ∃ v, Runs p (times "j" (r "d") (store (r "size") entry)) a v ∧
      CopyEq n a v ∧ ∀ j, j < d → old v n j = cand a i j := by
  apply row small dim _ fit
  intro u h j _
  constructor
  · change ⌊num u "size"⌋₊ = n
    rw [h.size,size,Nat.floor_natCast]
  · change cand u ⌊num u "a"⌋₊ ⌊(j:ℚ)⌋₊ = cand a i j
    rw [h.index,index,Nat.floor_natCast,Nat.floor_natCast,h.candidate]

def create (a : Point S) (t : ℕ) :=
  ((((a.set "epoch" t).set "size" 1).write ⟨"1/mass",0,0,0⟩ 1).set "remain" 1)

theorem create_frame (a : Point S) (t : ℕ) : FrameEq a.mem.heap (create a t).mem.heap :=
  (privateSet a (by simp [Protected]) _).trans
    ((privateSet _ (by simp [Protected]) _).trans
      ((privateWrite _ (by simp [Protected]) _ _ _).trans
        (privateSet _ (by simp [Protected]) _)))

theorem initializeRows (t : ℕ) (small : d ≤ p.K) (dim : num a "d" = d) :
    ∃ v, Runs p Signed.initCloud (a.set "epoch" t) v ∧ FrameEq a.mem.heap v.mem.heap ∧
      num v "size" = 1 ∧ mass v 0 = 1 ∧ num v "remain" = 1 ∧
      ∀ j, j < d → old v 0 j = 0 := by
  obtain ⟨v,copy,eq,values⟩ := row (a:=create a t) (p:=p) (x:=fun _ => 0) (n:=0)
    (col:=0) (e:=0) small dim (fun _ _ _ _ => ⟨rfl,rfl⟩) (fun _ _ => fit_zero _)
  refine ⟨v,?_,(create_frame a t).trans eq.frame,eq.size,eq.mass,
    eq.2 "remain" 0 0 (by decide) (.inl (by decide)),values⟩
  exact Runs.cons (.set (q:=1) rfl (fit_one _)) (Runs.cons
    (Runs.put (l:=0) (m:=0) (o:=0) (q:=1) rfl rfl rfl rfl (fit_one _))
    (Runs.cons (.set (q:=1) rfl (fit_one _)) (copy.cons Runs.skip)))

def extend (a : Point S) (n i : ℕ) :=
  (a.set "a" i).write ⟨"1/mass",n,0,0⟩ (load a i)
def copyPositive := block [
  put "mass" (r "size") (ans (r "a")),
  times "j" (r "d") (store (r "size") entry),inc "size" 1]
def compactBody := onlyIf (lt 0 (ans (r "a"))) copyPositive

theorem positive (small : d ≤ p.K) (dim : num a "d" = d) (size : num a "size" = n)
    (index : n+1 ≤ p.W) (yes : 0 < load a i) (word : bitsOK p.W (load a i))
    (fit : ∀ j, j < d → bitsOK p.W (cand a i j)) :
    ∃ v, Runs p compactBody (a.set "a" i) v ∧
      FrameEq a.mem.heap v.mem.heap ∧ v.mem.reply = a.mem.reply ∧
      num v "remain" = num a "remain" ∧ num v "size" = ↑(n+1:ℕ) ∧
      mass v n = load a i ∧ (∀ j, j < d → old v n j = cand a i j) ∧
      ∀ m, m < n → mass v m = mass a m ∧ ∀ j, old v m j = old a m j := by
  have ad : ⌊val (a.set "a" i).mem (r "size")⌋₊ = n := by
    change ⌊num a "size"⌋₊ = n
    rw [size,Nat.floor_natCast]
  have q : val (a.set "a" i).mem (ans (r "a")) = load a i := by
    change load a ⌊(i:ℚ)⌋₊ = load a i
    rw [Nat.floor_natCast]
  have test : val (a.set "a" i).mem (lt 0 (ans (r "a"))) = 1 := by
    change (if (0:ℚ) < val (a.set "a" i).mem (ans (r "a")) then (1:ℚ) else 0) = 1
    simp [q,yes]
  have setMass : Runs p (put "mass" (r "size") (ans (r "a"))) (a.set "a" i) (extend a n i) :=
    Runs.put ad rfl rfl q word
  obtain ⟨b,run,h,x⟩ := move (a:=extend a n i) (p:=p) (i:=i) (n:=n) small dim size rfl fit
  have add : Runs p (inc "size" 1) b (b.set "size" (↑(n+1:ℕ))) := by
    refine Runs.set ?_ (fit_nat index)
    change num b "size"+1 = _
    rw [h.size,show num (extend a n i) "size" = _ from size,Nat.cast_add_one]
  have doIt : Runs p copyPositive (a.set "a" i) (b.set "size" (↑(n+1:ℕ))) :=
    setMass.cons (run.cons (add.cons Runs.skip))
  have fr : FrameEq a.mem.heap (extend a n i).mem.heap :=
    (privateSet _ (by simp [Protected]) _).trans (privateWrite _ (by simp [Protected]) _ _ _)
  refine ⟨_,fun t => .internal (by simp [Point.cursor,compactBody,onlyIf,step,dispatch,test])
    rfl rfl (doIt t),fr.trans (h.frame.trans (privateSet _ (by simp [Protected]) _)),
    h.1,h.2 "remain" _ _ (by decide) (.inl (by decide)),rfl,?_,x,?_⟩
  · change mass b n = _
    rw [h.mass]
    simp [mass,extend,afterWrite]
  intro m hm
  constructor
  · change mass b m = _
    rw [h.mass]
    simp [mass,extend,afterWrite,afterSet,hm.ne]
  · intro j
    exact h.old hm

end FixedPoint.Online.Proof.Cells
