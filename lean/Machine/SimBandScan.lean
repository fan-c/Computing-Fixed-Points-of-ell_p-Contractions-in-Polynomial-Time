import Machine.SimSite

/-! Register proof for the search performed by Finite.vertex.
All reply words and all keys except the two scratch names are preserved. -/
namespace FixedPoint.Online.Proof.Selection
open Cells
variable {S : Type} {p : Env S} {a b u : Point S} {n m i j : ℕ}

structure Same (a b : Point S) (names : List String) : Prop where
  state : b.backend = a.backend
  past : b.past = a.past
  reply : b.mem.reply = a.mem.reply
  heap : ∀ s, s ∉ names → ∀ i j k, fetch ⟨s,i,j,k⟩ b.mem.heap = fetch ⟨s,i,j,k⟩ a.mem.heap

variable {names : List String}

theorem Same.refl (a : Point S) : Same a a names := ⟨rfl,rfl,rfl,fun _ _ _ _ _ => rfl⟩

theorem Same.trans (h : Same a b names) (g : Same b u names) : Same a u names :=
  ⟨g.state.trans h.state,g.past.trans h.past,g.reply.trans h.reply,fun s e i j k =>
    (g.heap s e i j k).trans (h.heap s e i j k)⟩

theorem Same.set (h : Same a b names) {s : String} (ok : s ∈ names) (q : ℚ) :
    Same a (b.set s q) names := by
  refine ⟨h.state,h.past,h.reply,?_⟩
  intro t e i j k
  have ne : t ≠ s := by rintro rfl;contradiction
  simp [Point.set,Point.write,push,fetch,beq_key,ne,h.heap t e]

theorem Same.cell (h : Same a b names) (s : String) (ok : s ∉ names) (i j : ℕ) :
    Cells.cell b s i j = Cells.cell a s i j := h.heap s ok i j 0

theorem Same.num (h : Same a b names) (s : String) (ok : s ∉ names) :
    Cells.num b s = Cells.num a s := h.heap s ok 0 0 0

def scratch := ["band","lookup"]
def checkEnd := lt (at₁ "endOf" (r "band")) (r "rel")
def jump := inc "band" 1
def findBand : List C := [set "band" 0,.loop "lookup" (2*r "half") checkEnd jump]

theorem findBand_loop
    (cut : ∀ j, j < n → (cell a "1/endOf" j 0 < num a "rel" ↔ j < m))
    (target : m < n) (width : n ≤ p.W) (fuel : ℕ) (count : i+fuel=n)
    (low : i ≤ m) (same : Same a u scratch) (idx : num u "band" = i) :
    ∃ b, (∀ t, Path p (.iter "lookup" i fuel checkEnd jump::t) u t b) ∧
      Same a b scratch ∧ num b "band" = m := by
  induction fuel generalizing i u with
  | zero => omega
  | succ fuel ih =>
    have stepTest : val (push u.mem ⟨"lookup",0,0,0⟩ i) checkEnd =
        if i < m then 1 else 0 := by
      change (if cell u "1/endOf" ⌊num u "band"⌋₊ 0 < num u "rel" then (1:ℚ) else 0) = _
      rw [idx,Nat.floor_natCast,same.cell _ (by decide),same.num _ (by decide)]
      simp only [cut i (by omega)]
    rcases low.lt_or_eq with hi|hi
    · let z := u.set "lookup" i
      have next : Runs p jump z (z.set "band" (i+1:ℕ)) := by
        apply Runs.set _ (fit_nat (p:=p) (n:=i+1) (by omega))
        change num u "band" + 1 = _
        rw [idx,Nat.cast_succ]
      have kept : Same a (z.set "band" (i+1:ℕ)) scratch :=
        (same.set (s:="lookup") (by decide) _).set (by decide) _
      obtain ⟨b,run,fr,id⟩ := ih (i:=i+1) (by omega) hi kept rfl
      rw [if_pos hi] at stepTest
      exact ⟨b,fun t => .internal (b:=z)
        (by simp [Point.cursor,step,dispatch,stepTest,z,Point.set,Point.write]) rfl rfl
        ((next _).join (run t)),fr,id⟩
    · rw [if_neg (by omega)] at stepTest
      exact ⟨u,fun _ => .internal (by simp [Point.cursor,step,dispatch,stepTest]) rfl rfl
        .refl,same,by rw [idx,hi]⟩

theorem findBand_spec
    (count : ⌊2*num a "half"⌋₊ = n)
    (cut : ∀ j, j < n → (cell a "1/endOf" j 0 < num a "rel" ↔ j < m))
    (target : m < n) (fuel : n ≤ p.K) (width : n ≤ p.W) :
    ∃ b, Front p findBand a b ∧ Same a b scratch ∧ num b "band" = m := by
  let z := a.set "band" 0
  have st : Runs p (set "band" 0) a z := .set rfl (fit_zero _)
  have s : Same a z scratch := (Same.refl a).set (by decide) _
  obtain ⟨b,run,fr,id⟩ := findBand_loop (p:=p) (i:=0) cut target width n (by simp)
    (Nat.zero_le _) s (by simp [z,Init.read_set])
  have len : ⌊val z.mem (2*r "half")⌋₊ = n := count
  have search : Runs p (.loop "lookup" (2*r "half") checkEnd jump) z b :=
    fun t => .internal (by simp [Point.cursor,step,dispatch,len,fuel]) rfl rfl (run t)
  exact ⟨b,.cons st (.cons search .nil),fr,id⟩

end FixedPoint.Online.Proof.Selection
