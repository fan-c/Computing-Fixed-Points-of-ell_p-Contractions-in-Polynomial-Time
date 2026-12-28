import Machine.NumMove

noncomputable section
namespace FixedPoint.Online.Proof.Walk
open One One.Paper Bits.Signed Tariff.Signed.Tape Cells Selection Bits Finset
variable {S : Type} {p : Env S} [NeZero p.x.d] {P : One.Input (Fin p.x.d)}
  {w : Fin p.x.d → Raw} {a v : Point S} {t level : ℕ}

variable {n : ℕ} {s : Layer (p:=p) P w n}
  {ord : s.c.A ≃ Fin (Fintype.card s.c.A)} {j : Sign (Fin p.x.d)}

open Check
variable {i : CloudStep.Atoms s} {k : ℕ}

def discount (p : Env S) [NeZero p.x.d] (P : One.Input (Fin p.x.d))
    (x : Fin p.x.d → ℝ) (j : Fin p.x.d) := (device P p.x.snap).feed.Y x j - x j

theorem discountWidth (level : ℕ) (eps : (p.x.eps:ℝ) = P.ε)
    (stock : Stock P w t) {z : Fin p.x.d → ℝ} (lat : (plan P).lattice z) (j : Fin p.x.d) :
    Short ((scaleD p P level).W 2) (discount p P (physical (mode w) z) j) := by
  let D := scaleD p P level
  have y := (rounded (Tariff.Signed.fits P) p.x.snap _ (physical_cube (mode w) z) j).up (D.base 1)
  have sw := seedBound p P level
  unfold seedSize at sw
  have l := D.mono (by decide : 0 ≤ 1)
  have x : Short (D.W 1) (physical (mode w) z j) :=
    (locationBound stock lat j).up (by unfold D at *;omega)
  refine (((Bits.one.sub (baseScale level eps)).mul y).sub x).up ?_
  exact le_trans (by change 0+D.W 1+1+D.W 1+D.W 1+1 ≤ _;omega) (enlarge D 1)

theorem rank_eval (p : Env S) [NeZero p.x.d] (P : One.Input (Fin p.x.d))
    (w : Fin p.x.d → Raw) (z : Fin p.x.d → ℝ) (l : Fin p.x.d) :
    One.clip z l + discount p P (physical (mode w) z) l/2 = (Oper (p:=p) P w).eval z l := by
  rw [← rank_exact (mode w) z l,Axis.rank]
  change _ + (_ - _) / 2 =
    ((mode w l).F (physical (mode w) z l) + (device P p.x.snap).feed.Y (physical (mode w) z) l) / 2
  ring

theorem evalWidth (level : ℕ) (eps : (p.x.eps:ℝ) = P.ε)
    (stock : Stock P w t) {z : Fin p.x.d → ℝ} (lat : (plan P).lattice z) (j : Fin p.x.d) :
    Short ((scaleD p P level).W 3) ((Oper (p:=p) P w).eval z j) := by
  let D := scaleD p P level
  have sw := (seedBound p P level).trans (D.mono (by decide : 0 ≤ 2))
  unfold seedSize at sw
  rw [← rank_eval]
  have two : Short 1 2 := shortInt int2 (by norm_num)
  refine ((clipBound lat j).add ((discountWidth level eps stock lat j).div two)).up ?_
  exact le_trans (by change pitch P+(D.W 2+1)+1 ≤ _;omega) (enlarge D 2)

def balKeys := ["j","z","G","2/balance"]
def balCode := block [
  set "z" (r "h"*Signed.candidate (r "col") (r "j")),
  set "G" (Online.clip (r "z")+((1-r "gamma")*ans (r "j")-Signed.x (r "col") (r "j"))/2),
  put₂ "balance" (r "col") (r "j") ((1-r "remain")*r "G"-r "z")]

theorem balRow (size : Fits (p:=p) P level) (eps : (p.x.eps:ℝ) = P.ε)
    (stock : Stock P w t) (hn : n < (plan P).K) (head : Header p P t w a)
    (col : num a "col" = k) (row : RowAt (p:=p) a s i k)
    (time : (num a "remain":ℝ) = 1-(plan P).time (n+1))
    (loc : ∀ j : Fin p.x.d, (cell a "2/x" k j.val:ℝ) =
      physical (mode w) (One.pool (plan P).h s.c i) j)
    (reply : vector p.x.d a.mem.reply =
      (device P p.x.snap).O (physical (mode w) (One.pool (plan P).h s.c i))) :
    ∃ v, Runs p Signed.residual a v ∧ Same a v balKeys ∧
      (∀ j : Fin p.x.d, (Cells.balance v k j.val:ℝ) = CloudStep.matrix s i j ∧
        bitsOK p.W (Cells.balance v k j.val)) ∧
      ∀ l, l ≠ k → ∀ j, Cells.balance v l j = Cells.balance a l j := by
  let z := One.pool (plan P).h s.c i
  let x := physical (mode w) z
  let D := scaleD p P level
  have lat : (plan P).lattice z := (plan P).moved_lattice (s.grid i.2) i.1
  have short := Tariff.Signed.Tape.matrix (Tariff.Signed.fits P) (seedBound p P level)
    stock (baseRegisters level eps) (rounded (Tariff.Signed.fits P) p.x.snap) hn s i
  let R (l : ℕ) (b : Point S) := Same a b balKeys ∧
    (∀ h, h ≠ k → ∀ j, Cells.balance b h j = Cells.balance a h j) ∧
    ∀ j : Fin p.x.d, j.val < l → (Cells.balance b k j.val:ℝ) = CloudStep.matrix s i j ∧
      bitsOK p.W (Cells.balance b k j.val)
  have dim : ⌊val a.mem (r "d")⌋₊ = p.x.d := by rw [reg,head.dim,Nat.floor_natCast]
  have start : R 0 a := ⟨Same.refl a,fun _ _ _ => rfl,fun _ h => by omega⟩
  have body (l : ℕ) (hl : l < p.x.d) (u : Point S) (pre : R l u) :
      ∃ v, Runs p balCode (u.set "j" l) v ∧ R (l+1) v := by
    let j : Fin p.x.d := ⟨l,hl⟩
    let b := u.set "j" l
    have f : Same a b balKeys := pre.1.set (by decide) _
    let q := num b "h"*cand b k l
    let d := b.set "z" q
    let g := max 0 (min 1 q) + ((1-num b "gamma")*part b.mem.reply l-cell b "2/x" k l)/2
    let o := d.set "G" g
    let v := (1-num b "remain")*g-q
    have ix := (f.num "col" (by decide)).trans col
    have eq : (q:ℝ) = z j := by
      unfold q
      rw [Rat.cast_mul,f.num _ (by decide),head.spacing,mul_comm]
      exact row.frame f (by decide) j
    have qok : bitsOK p.W q := by
      apply fits _ ((seedBound p P level).trans (size.high (by decide)))
      rw [eq];exact Tariff.Signed.Tape.length lat (inPool s hn i) j
    have eg : (g:ℝ) = (Oper (p:=p) P w).eval z j := by
      have rep : (part b.mem.reply l:ℝ) = (device P p.x.snap).O x j := by
        rw [f.reply];exact congrFun reply j
      unfold g
      rw [Rat.cast_add,Rat.cast_max,Rat.cast_zero,Rat.cast_min,Rat.cast_one,eq,
        Rat.cast_div,Rat.cast_sub,Rat.cast_mul,Rat.cast_sub,Rat.cast_one,
        f.num _ (by decide),head.gamma,rep,f.cell _ (by decide),Rat.cast_ofNat,
        show (cell a "2/x" k l:ℝ) = x j from loc j]
      exact rank_eval p P w z j
    have gok : bitsOK p.W g := by
      apply fits _ (size.high (by decide : 3 ≤ 32))
      rw [eg];exact evalWidth level eps stock lat j
    have ev : (v:ℝ) = CloudStep.matrix s i j := by
      unfold v
      rw [Rat.cast_sub,Rat.cast_mul,Rat.cast_sub,Rat.cast_one,f.num _ (by decide),
        time,sub_sub_cancel,eg,eq]
      rfl
    have vok : bitsOK p.W v := by
      apply fits _ (size.high (by decide : 4 ≤ 32))
      rw [ev];exact short j
    let y := o.write ⟨"2/balance",k,l,0⟩ v
    have go : Runs p balCode b y := by
      refine .cons (.set ?_ qok) (.cons (.set ?_ gok) (.cons
        (Runs.put ?_ ?_ rfl rfl vok) .skip))
      · change num b "h"*cand b ⌊num b "col"⌋₊ ⌊(l:ℚ)⌋₊ = _
        rw [ix,Nat.floor_natCast,Nat.floor_natCast]
      · change max 0 (min 1 q)+((1-num b "gamma")*part b.mem.reply ⌊(l:ℚ)⌋₊-
          cell b "2/x" ⌊num b "col"⌋₊ ⌊(l:ℚ)⌋₊)/2 = _
        rw [ix,Nat.floor_natCast,Nat.floor_natCast]
      · change ⌊num b "col"⌋₊ = _
        rw [ix,Nat.floor_natCast]
      · exact Nat.floor_natCast _
    have kept : Same a o balKeys := (f.set (s:="z") (by decide) _).set (by decide) _
    have old (h j : ℕ) : cell o "2/balance" h j = cell u "2/balance" h j := rfl
    refine ⟨y,go,kept.write (by decide) _ _ _,?_,?_⟩
    · intro h ne j
      unfold Cells.balance y
      rw [afterWrite,if_neg (by simp [ne]),old]
      exact pre.2.1 h ne j
    intro h hr
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hr) with e|e
    · have ej : h = j := Fin.ext e
      subst h
      simpa [Cells.balance,y,afterWrite,j] using And.intro ev vok
    unfold Cells.balance y
    rw [afterWrite,if_neg (by simp [e.ne]),old]
    exact pre.2.2 _ e
  obtain ⟨v,run,fr,other,entries⟩ := iterate (R:=R) (s:="j") dim
    (Nat.le_of_succ_le size.dims.1) start body
  exact ⟨v,run,fr,fun j => entries j j.isLt,other⟩

end FixedPoint.Online.Proof.Walk
