import Machine.NumExtrema

noncomputable section
namespace FixedPoint.Online.Proof.Walk
open One One.Paper Bits.Signed Tariff.Signed.Tape Cells Selection Bits Finset Check
variable {S : Type} {p : Env S} [NeZero p.x.d] {P : One.Input (Fin p.x.d)}
  {w : Fin p.x.d → Raw} {a v : Point S} {t level : ℕ}

variable {u : Point S} {i m : ℕ} {g : Bundle (p:=p) P w} {order : Ranks a m g.c.A}
  {k : g.c.A}

def normKeys := "norm"::edgeKeys
def testCoord := block [
  inc "norm" (mag ((1-r "gamma")*ans (r "j")-Signed.x (r "a") (r "j"))),
  put "lo" (r "j") (lo (at₁ "lo" (r "j")) (Signed.x (r "a") (r "j"))),
  put "hi" (r "j") (hi (at₁ "hi" (r "j")) (Signed.x (r "a") (r "j")))]

def RangeAt (g : Bundle (p:=p) P w) (order : Ranks a m g.c.A) (i : ℕ) (v : Point S) :=
  ∀ j : Fin p.x.d, Encloses p g order i j (lower v j.val) (upper v j.val)

theorem RangeAt.carry (h : RangeAt (p:=p) g order i u)
    (e : ∀ s ∈ ["1/lo","1/hi"], ∀ j, cell v s j 0 = cell u s j 0) :
    RangeAt (p:=p) g order i v := by
  intro j
  unfold lower upper
  rw [e _ (by decide),e "1/hi" (by decide)]
  exact h j

theorem computeExtrema (size : Fits (p:=p) P level) (eps : (p.x.eps:ℝ) = P.ε)
    (stock : Stock P w t) (head : Header p P t w u)
    (pre : RangeAt (p:=p) g order i u) (pos : order.position k = i) (row : num u "a" = i)
    (site : ∀ j : Fin p.x.d, (cell u "2/x" i j.val:ℝ) = g.x k j)
    (reply : vector p.x.d u.mem.reply = (device P p.x.snap).O (g.x k)) :
    ∃ o, Front p computeNorm u o ∧ Same u o normKeys ∧ RangeAt (p:=p) g order (i+1) o ∧
      (num o "norm":ℝ) = One.dist₁ ((device P p.x.snap).feed.Y (g.x k)) (g.x k) := by
  let R (l : ℕ) (b : Point S) := Same u b normKeys ∧ (num b "norm":ℝ) = normVal (p:=p) g k l ∧
    ∀ j : Fin p.x.d, Encloses p g order (if j.val < l then i+1 else i) j
      (lower b j.val) (upper b j.val)
  let v := u.set "norm" 0
  have start : R 0 v := by
    refine ⟨(Same.refl _).set (by decide) _,?_,fun j => ?_⟩
    · rw [show num v "norm" = 0 from rfl,Rat.cast_zero];exact (partialZero _ _).symm
    · rw [if_neg (Nat.not_lt_zero _)];exact pre j
  have len : ⌊val v.mem (r "d")⌋₊ = p.x.d := by
    change ⌊num u "d"⌋₊ = _
    rw [head.dim,Nat.floor_natCast]
  have body (l : ℕ) (hl : l < p.x.d) (b : Point S) (h : R l b) :
      ∃ y, Runs p testCoord (b.set "j" l) y ∧ R (l+1) y := by
    let j : Fin p.x.d := ⟨l,hl⟩
    let z := b.set "j" l
    let q := cell b "2/x" i l
    let d := (1-num b "gamma")*part b.mem.reply l-q
    let s := num b "norm"+|d|
    let low := min (lower b l) q
    let high := max (upper b l) q
    let y := ((z.set "norm" s).write ⟨"1/lo",l,0,0⟩ low).write ⟨"1/hi",l,0,0⟩ high
    have ix := (h.1.num "a" (by decide)).trans row
    have x : (q:ℝ) = g.x k j := by unfold q;rw [h.1.cell _ (by decide)];exact site j
    have ok : bitsOK p.W q := by
      apply fits _ (covers size).2.2.2.2
      rw [x];exact locationBound stock (g.grid k) j
    have e : (d:ℝ) = discount p P (g.x k) j := by
      unfold d
      rw [Rat.cast_sub,Rat.cast_mul,Rat.cast_sub,Rat.cast_one,h.1.num _ (by decide),
        head.gamma,x,h.1.reply,show (part u.mem.reply l:ℝ) = _ from congrFun reply j]
      rfl
    have sum : (s:ℝ) = normVal (p:=p) g k (l+1) := by
      unfold s
      rw [Rat.cast_add,Rat.cast_abs,e,h.2.1]
      exact (partialMore (Equiv.refl _) (fun j => |discount p P (g.x k) j|) j rfl).symm
    have short : bitsOK p.W s := by
      apply fits _ (size.high (by decide : 3 ≤ 32))
      rw [sum];exact normWidth level eps stock g k _
    have ready := h.2.2 j
    rw [if_neg (by change ¬ l < l;omega)] at ready
    have next := ready.extend pos x ok
    have run : Runs p testCoord z y := by
      refine .cons (.set ?_ short) (.cons (Runs.put (Nat.floor_natCast l) rfl rfl ?_ next.left)
        (.cons (Runs.put (Nat.floor_natCast l) rfl rfl ?_ next.right) .skip))
      · let t := (1-num b "gamma")*part b.mem.reply ⌊(l:ℚ)⌋₊-
          cell b "2/x" ⌊num b "a"⌋₊ ⌊(l:ℚ)⌋₊
        change num b "norm" + max t (0-t) = _
        unfold t
        rw [zero_sub,← abs_eq_max_neg,Nat.floor_natCast,ix,Nat.floor_natCast]
      · change min (lower b ⌊(l:ℚ)⌋₊) (cell b "2/x" ⌊num b "a"⌋₊ ⌊(l:ℚ)⌋₊) = _
        rw [Nat.floor_natCast,ix,Nat.floor_natCast]
      · change max (upper b ⌊(l:ℚ)⌋₊) (cell b "2/x" ⌊num b "a"⌋₊ ⌊(l:ℚ)⌋₊) = _
        rw [Nat.floor_natCast,ix,Nat.floor_natCast]
    refine ⟨y,run,(((h.1.set (s:="j") (by decide) _).set (s:="norm")
      (by decide) _).write (s:="1/lo") (by decide) _ _ _).write (by decide) _ _ _,sum,?_⟩
    intro c
    by_cases hc : c.val = l
    · have eq : c = j := Fin.ext hc
      subst c
      simpa [y,lower,upper,afterWrite,j,low,high] using next
    have iff : c.val < l+1 ↔ c.val < l := by omega
    simpa [y,z,lower,upper,afterWrite,afterSet,hc,iff] using h.2.2 c
  obtain ⟨o,run,fr,sum,valid⟩ := iterate (s:="j") (R:=R) len
    (Nat.le_of_succ_le size.dims.1) start body
  refine ⟨o,.cons (.set rfl (fit_zero _)) (.cons run .nil),fr,?_,?_⟩
  · intro j
    have e := valid j
    rw [if_pos j.isLt] at e
    exact e
  · rw [sum,normVal,partialLast];rfl

end FixedPoint.Online.Proof.Walk
