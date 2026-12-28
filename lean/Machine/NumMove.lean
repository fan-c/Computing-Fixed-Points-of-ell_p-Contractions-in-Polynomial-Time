import Machine.NumPrice

noncomputable section
namespace FixedPoint.Online.Proof.Walk
open One One.Paper Bits.Signed Tariff.Signed.Tape Cells Selection Bits Finset
variable {S : Type} {p : Env S} [NeZero p.x.d] {P : One.Input (Fin p.x.d)}
  {w : Fin p.x.d → Raw} {a v : Point S} {t level : ℕ}

variable {n : ℕ} {s : Layer (p:=p) P w n}
  {ord : s.c.A ≃ Fin (Fintype.card s.c.A)} {j : Sign (Fin p.x.d)}

def moveKeys := ["j","2/candidate"]
def shiftWord := Signed.old (r "source") (r "j")+
  eq (r "moveCoord") (r "j")*(2*r "direction"-1)
def shiftCode := put₂ "candidate" (r "col") (r "j") shiftWord

variable {i : CloudStep.Atoms s} {k : ℕ}

theorem shift (size : Fits (p:=p) P level) (hn : n < (plan P).K)
    (head : Header p P t w a) (prior : Prior (p:=p) a s ord)
    (col : num a "col" = k) (coord : num a "moveCoord" = i.1.1.val)
    (dir : num a "direction" = (face i.1.2).val)
    (src : num a "source" = (ord i.2).val) :
    ∃ v, Runs p moveRows a v ∧ Same a v moveKeys ∧ RowAt (p:=p) v s i k ∧
      ∀ l, l ≠ k → ∀ j, cand v l j = cand a l j := by
  let x := One.pool (plan P).h s.c i
  let R (l : ℕ) (b : Point S) := Same a b moveKeys ∧
    (∀ h, h ≠ k → ∀ j, cand b h j = cand a h j) ∧
    ∀ j : Fin p.x.d, j.val < l → (cand b k j.val:ℝ)*(plan P).h = x j
  have dim : ⌊val a.mem (r "d")⌋₊ = p.x.d := by rw [reg,head.dim,Nat.floor_natCast]
  have start : R 0 a := ⟨Same.refl a,fun _ _ _ => rfl,fun _ h => by omega⟩
  have body (l : ℕ) (hl : l < p.x.d) (u : Point S) (pre : R l u) :
      ∃ v, Runs p shiftCode (u.set "j" l) v ∧ R (l+1) v := by
    let j : Fin p.x.d := ⟨l,hl⟩
    let b := u.set "j" l
    have f : Same a b moveKeys := pre.1.set (by decide) _
    let q := val b.mem shiftWord
    have value : (q:ℝ)*(plan P).h = x j := by
      change ((cell b "2/old" ⌊num b "source"⌋₊ ⌊(l:ℚ)⌋₊ +
        (if num b "moveCoord" = (l:ℚ) then 1 else 0)*(2*num b "direction"-1):ℚ):ℝ)*_ = _
      rw [f.num "source" (by decide),src,f.num "moveCoord" (by decide),coord,
        f.num "direction" (by decide),dir,f.cell _ (by decide),Nat.floor_natCast,Nat.floor_natCast,
        Rat.cast_add,Rat.cast_mul,Rat.cast_sub,Rat.cast_one,Rat.cast_mul,Rat.cast_ofNat,
        Rat.cast_natCast,faceVal,add_mul]
      have atOld : (cell a "2/old" (ord i.2).val l:ℝ)*(plan P).h = s.c.z i.2 j :=
        prior.old i.2 j
      rw [atOld]
      change _ = s.c.z i.2 j + (plan P).h * One.dir i.1 j
      by_cases e : i.1.1 = j
      · rw [if_pos (by exact_mod_cast (show i.1.1.val = l from congrArg Fin.val e)),
          Rat.cast_one,one_mul,One.dir,if_pos e,mul_comm]
      · have diff : i.1.1.val ≠ l := fun r => e (Fin.ext r)
        rw [if_neg (by exact_mod_cast diff),Rat.cast_zero,zero_mul,zero_mul,
          One.dir,if_neg e,mul_zero]
    have fit := integer_position (p:=p) (j:=j)
      ((plan P).moved_lattice (s.grid i.2) i.1) (inPool s hn i) value
      ((Nat.le_of_succ_le (Tariff.Signed.fits P).limit).trans size.limits.2)
    let v := b.write ⟨"2/candidate",k,l,0⟩ q
    have put : Runs p shiftCode b v := by
      refine Runs.put ?_ ?_ rfl rfl fit
      · rw [reg,f.num _ (by decide),col,Nat.floor_natCast]
      · exact Nat.floor_natCast _
    refine ⟨v,put,f.write (by decide) _ _ _,?_,?_⟩
    · intro h ne r
      unfold cand v b
      rw [afterWrite,if_neg (by simp [ne]),afterSet,if_neg (by simp)];exact pre.2.1 h ne _
    intro h hr
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hr) with e|e
    · have ej : h = j := Fin.ext e
      subst h
      simpa [cand,v,afterWrite,j] using value
    unfold cand v b
    rw [afterWrite,if_neg (by simp [e.ne]),afterSet,if_neg (by simp)]
    exact pre.2.2 _ e
  obtain ⟨v,run,fr,other,entries⟩ := iterate (R:=R) (s:="j") dim
    (Nat.le_of_succ_le size.dims.1) start body
  exact ⟨v,run,fr,fun j => entries j j.isLt,other⟩

theorem remainWidth (level : ℕ) (eps : (p.x.eps:ℝ) = P.ε) (hn : n ≤ (plan P).K) :
    Short ((scaleD p P level).W 2) (1-(plan P).time n) := by
  let D := scaleD p P level
  let b := Tariff.Signed.capacity P
  have base := (baseRegisters level eps _ (Bits.includeIn le_rfl)).some
  have pos := (D.base 1)
  have cap : n ≤ b.H := hn.trans (Nat.le_of_succ_le (Tariff.Signed.fits P).limit)
  rw [Plan.time,sub_sub_cancel]
  have two : Short 1 2 := shortInt int2 (by norm_num)
  refine ((Bits.one.sub (base.step.down.div (two.mul base.dim.down))).pow n).up ?_
  refine le_trans ?_ (enlarge D 1)
  rw [mul_comm]
  exact (Nat.mul_le_mul cap (show 0+(D.W 1+(1+D.W 1))+1 ≤ 64*D.W 1+64 by omega)).trans
    (by unfold b;omega)

end FixedPoint.Online.Proof.Walk
