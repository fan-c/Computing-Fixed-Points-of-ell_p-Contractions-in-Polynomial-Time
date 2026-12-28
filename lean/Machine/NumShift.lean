import Machine.NumSeek

noncomputable section
namespace FixedPoint.Online.Proof.Slices
open One.Paper Bits.Signed Bits Cells Selection
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {c : Curve m} {x : ℝ}

def shiftNames := ["top","move","from","2/edge","2/u"]
def slide := block [
  set "from" (r "top"-r "move"),
  put₂ "edge" (r "ja") (r "from"+1) (edge (r "ja") (r "from")),
  put₂ "u" (r "ja") (r "from") (ht (r "ja") (r "from"-1))]
def amount := r "top"+1-r "pos"
def openGap : List C := [set "top" count,times "move" amount slide]

structure Shifted (a : Point S) (j : ℕ) (c : Curve m) (k : ℕ) (v : Point S) : Prop where
  frame : Keeps a v j shiftNames
  top : num v "top" = m
  edge : ∀ l, l ≤ m-k → (cell v "2/edge" j l:ℝ) = c.e l
  height : ∀ l, l < m → l ≤ m-k → (cell v "2/u" j l:ℝ) = c.u l
  pushed : ∀ l, m-k < l → l ≤ m → (cell v "2/edge" j (l+1):ℝ) = c.e l
  raised : ∀ l, m-k ≤ l → l < m → (cell v "2/u" j (l+1):ℝ) = c.u l

theorem slideOne (h : Shifted a j c k v) (axis : num a "ja" = j)
    (width : Width c w) (room : w ≤ p.W) (size : m ≤ p.W) (hk : k < m) :
    ∃ y, Runs p slide (v.set "move" k) y ∧ Shifted a j c (k+1) y := by
  let l := m-k-1
  have index : m-k = l+1 := by unfold l;omega
  have lm : l < m := by omega
  let q := cell v "2/edge" j (l+1)
  let d := cell v "2/u" j l
  let b := (v.set "move" k).set "from" (l+1:ℕ)
  let y := (b.write ⟨"2/edge",j,l+1+1,0⟩ q).write ⟨"2/u",j,l+1,0⟩ d
  have qe : (q:ℝ) = c.e (l+1) := h.edge _ index.ge
  have de : (d:ℝ) = c.u l := h.height _ lm (by omega)
  have fitQ : bitsOK p.W q := fits (qe.symm ▸ width.edges _ lm) room
  have fitD : bitsOK p.W d := fits (de.symm ▸ width.heights _ lm) room
  have ix := (h.frame.num "ja" (by decide)).trans axis
  have go : Runs p slide (v.set "move" k) y := by
    refine .cons (.set ?_ (fit_nat (p:=p) (n:=l+1) (by omega)))
      (.cons (Runs.put ?_ ?_ rfl ?_ fitQ) (.cons (Runs.put ?_ ?_ rfl ?_ fitD) .skip))
    · change num v "top" - (k:ℚ) = _
      rw [h.top,← Nat.cast_sub hk.le,index]
    · change ⌊num v "ja"⌋₊ = _
      rw [ix,Nat.floor_natCast]
    · change ⌊((l+1:ℕ):ℚ)+1⌋₊ = _
      rw [← Nat.cast_succ,Nat.floor_natCast]
    · change cell v "2/edge" ⌊num v "ja"⌋₊ ⌊((l+1:ℕ):ℚ)⌋₊ = _
      rw [ix,Nat.floor_natCast,Nat.floor_natCast]
    · change ⌊num v "ja"⌋₊ = _
      rw [ix,Nat.floor_natCast]
    · exact Nat.floor_natCast _
    · change cell v "2/u" ⌊num v "ja"⌋₊ ⌊((l+1:ℕ):ℚ)-1⌋₊ = _
      rw [ix,Nat.floor_natCast,Nat.cast_succ,add_sub_cancel_right,Nat.floor_natCast]
  have e (r : ℕ) : cell y "2/edge" j r = if r=l+1+1 then q else cell v "2/edge" j r := by
    simp [y,b,afterWrite,afterSet]
  have z (r : ℕ) : cell y "2/u" j r = if r=l+1 then d else cell v "2/u" j r := by
    simp [y,b,afterWrite,afterSet]
  refine ⟨y,go,?_,h.top,?_,?_,?_,?_⟩
  · exact ((((h.frame.set (s:="move") (by decide) (by decide) _).set (s:="from")
      (by decide) (by decide) _).write (s:="2/edge") (by decide) _ _).write (by decide) _ _)
  · intro r hr;rw [e,if_neg (by omega)];exact h.edge _ (by omega)
  · intro r hr hh;rw [z,if_neg (by omega)];exact h.height _ hr (by omega)
  · intro r hr hh
    rw [e]
    by_cases caseEq : r = l+1
    · subst r;rw [if_pos rfl];exact qe
    rw [if_neg (by omega)]
    exact h.pushed _ (by omega) hh
  · intro r hr hh
    rw [z]
    by_cases caseEq : r = l
    · subst r;rw [if_pos rfl];exact de
    rw [if_neg (by omega)]
    exact h.raised _ (by omega) hh

theorem shiftLoop (data : Reads a j c) (axis : num a "ja" = j) (ix : num a "pos" = (i+1:ℕ))
    (hi : i < m) (width : Width c w) (room : w ≤ p.W) (size : m ≤ p.W) (fuel : m ≤ p.K) :
    ∃ y, Front p openGap a y ∧ Shifted a j c (m-i) y := by
  let b := a.set "top" m
  have setTop : Runs p (set "top" count) a b := by
    refine .set ?_ (fit_nat (p:=p) size)
    change cell a "1/m" ⌊num a "ja"⌋₊ 0 = _
    rw [axis,Nat.floor_natCast,data.len]
  have start : Shifted a j c 0 b :=
    ⟨(Keeps.refl a).set (by decide) (by decide) _,rfl,data.edge,
      fun r hr _ => data.ht _ hr,fun _ x y => by omega,fun _ x y => by omega⟩
  have d : ⌊val b.mem amount⌋₊ = m-i := by
    change ⌊(m:ℚ)+1-num a "pos"⌋₊ = _
    rw [ix,← Nat.cast_succ,← Nat.cast_sub (by omega),Nat.floor_natCast,Nat.succ_sub_succ_eq_sub]
  obtain ⟨v,run,state⟩ := iterate (R:=Shifted a j c) (s:="move") (c:=slide) d
    (by omega : m-i ≤ p.K) start (fun _ hk _ h => slideOne h axis width room size (by omega))
  exact ⟨v,.cons setTop (.cons run .nil),state⟩

end FixedPoint.Online.Proof.Slices
