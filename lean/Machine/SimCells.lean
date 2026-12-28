import Machine.SimResults

namespace FixedPoint.Online.Proof.Cells
open Check
variable {S : Type} {p : Env S} {a b u : Point S} {q : ℚ} {n d k i j : ℕ}

def cell (a : Point S) (name : String) (i j : ℕ) := fetch ⟨name,i,j,0⟩ a.mem.heap
def num (a : Point S) (s : String) := cell a s 0 0
def old (a : Point S) := cell a "2/old"
def mass (a : Point S) (i : ℕ) := cell a "1/mass" i 0
def cand (a : Point S) := cell a "2/candidate"
def load (a : Point S) (i : ℕ) := part a.mem.reply i

theorem reg (a : Point S) (s : String) : val a.mem (r s) = num a s := rfl

theorem beq_key (s t : String) (i j k l m n : ℕ) :
    (Key.mk s i j k == Key.mk t l m n) = (s == t && (i == l && (j == m && k == n))) := rfl

theorem afterWrite (a : Point S) (s t : String) (i j k l : ℕ) (q : ℚ) :
    cell (a.write ⟨s,i,j,0⟩ q) t k l =
      if t = s ∧ k = i ∧ l = j then q else cell a t k l := by
  simp [cell,Point.write,push,fetch,beq_key]

theorem afterSet (a : Point S) (s t : String) (k l : ℕ) (q : ℚ) :
    cell (a.set s q) t k l =
      if t = s ∧ k = 0 ∧ l = 0 then q else cell a t k l := afterWrite _ _ _ _ _ _ _ _

/-- Values needed by subsequent stages outside the scratch registers. -/
def Protected (s : String) := s ≠ "epoch" ∧ s ≠ "a" ∧ s ≠ "j" ∧ s ≠ "size" ∧
  s ≠ "1/mass" ∧ s ≠ "2/old" ∧ s ≠ "remain" ∧ s ≠ "1/wire"
def FrameEq (h g : Heap) :=
  ∀ s, Protected s → ∀ i j, fetch ⟨s,i,j,0⟩ g = fetch ⟨s,i,j,0⟩ h

theorem FrameEq.refl (h : Heap) : FrameEq h h := fun _ _ _ _ => rfl
theorem FrameEq.trans {h g f : Heap} (a : FrameEq h g) (b : FrameEq g f) : FrameEq h f :=
  fun s c i j => (b s c i j).trans (a s c i j)

theorem privateWrite (a : Point S) {s : String} (h : ¬ Protected s) (i j : ℕ) (q : ℚ) :
    FrameEq a.mem.heap (a.write ⟨s,i,j,0⟩ q).mem.heap := by
  intro t g k l
  have v : t ≠ s := fun z => h (z ▸ g)
  change cell _ _ _ _ = cell a _ _ _
  rw [afterWrite,if_neg (by tauto)]

theorem privateSet (a : Point S) {s : String} (h : ¬ Protected s) (q : ℚ) :
    FrameEq a.mem.heap (a.set s q).mem.heap := privateWrite a h _ _ q

def CopyEq (n : ℕ) (a b : Point S) :=
  b.mem.reply = a.mem.reply ∧
  ∀ s i j, s ≠ "j" → (s ≠ "2/old" ∨ i ≠ n) → cell b s i j = cell a s i j

theorem CopyEq.refl (a : Point S) : CopyEq n a a := ⟨rfl,fun _ _ _ _ _ => rfl⟩

theorem CopyEq.frame (h : CopyEq n a b) : FrameEq a.mem.heap b.mem.heap :=
  fun s g i j => h.2 s i j g.2.2.1 (.inl g.2.2.2.2.2.1)

theorem CopyEq.dim (h : CopyEq n a b) : num b "d" = num a "d" :=
  h.2 "d" 0 0 (by decide) (.inl (by decide))

theorem CopyEq.size (h : CopyEq n a b) : num b "size" = num a "size" :=
  h.2 "size" 0 0 (by decide) (.inl (by decide))

theorem CopyEq.index (h : CopyEq n a b) : num b "a" = num a "a" :=
  h.2 "a" 0 0 (by decide) (.inl (by decide))

theorem CopyEq.candidate (h : CopyEq n a b) : cand b i j = cand a i j :=
  h.2 "2/candidate" i j (by decide) (.inl (by decide))

theorem CopyEq.mass (h : CopyEq n a b) : Cells.mass b i = Cells.mass a i :=
  h.2 "1/mass" i 0 (by decide) (.inl (by decide))

theorem CopyEq.old (h : CopyEq n a b) (u : i < n) : Cells.old b i j = Cells.old a i j :=
  h.2 "2/old" i j (by decide) (.inr u.ne)

def saveCell (a : Point S) (n j : ℕ) (q : ℚ) :=
  (a.set "j" j).write ⟨"2/old",n,j,0⟩ q

theorem CopyEq.grow (h : CopyEq n a b) : CopyEq n a (saveCell b n j q) := by
  refine ⟨h.1,?_⟩
  intro s x y w g
  unfold saveCell
  rw [afterWrite,if_neg (by tauto),afterSet,if_neg (by tauto)]
  exact h.2 _ _ _ w g

theorem old_saved (b : Point S) (n j : ℕ) (q : ℚ) (i : ℕ) :
    old (saveCell b n j q) n i = if i = j then q else old b n i := by
  simp [old,saveCell,afterWrite,afterSet]

theorem fit_zero (w : ℕ) : bitsOK w 0 := by simp [bitsOK,show Nat.log2 1 = 0 from rfl]
theorem fit_one (w : ℕ) : bitsOK w 1 := by norm_num [bitsOK,show Nat.log2 1 = 0 from rfl]
theorem fit_nat (h : n ≤ p.W) : bitsOK p.W (n:ℚ) := by
  apply fits (n:=n) _ h
  rw [Rat.cast_natCast]
  exact Bits.shortInt (Bits.intN _) ((abs_of_nonneg (by positivity)).le.trans (Bits.bitNat _))

end FixedPoint.Online.Proof.Cells
