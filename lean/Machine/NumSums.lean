import Machine.NumPower

noncomputable section
namespace FixedPoint.Online.Proof.Walk
open One One.Paper Bits.Signed Tariff.Signed.Tape Cells Selection Bits Finset

section
variable {I : Type} [Fintype I] {d n k : ℕ}
def partialAt (ord : I ≃ Fin n) (f : I → ℝ) (k : ℕ) :=
  ∑ i ∈ univ.filter (fun i => (ord i).val < k), f i

theorem partialZero (ord : I ≃ Fin n) (f : I → ℝ) : partialAt ord f 0 = 0 := by
  simp [partialAt]

theorem partialLast (ord : I ≃ Fin n) (f : I → ℝ) : partialAt ord f n = ∑ i, f i := by
  simp [partialAt]

theorem partialMore (ord : I ≃ Fin n) (f : I → ℝ) (i : I) (e : (ord i).val = k) :
    partialAt ord f (k+1) = partialAt ord f k + f i := by
  classical
  have a : univ.filter (fun j => (ord j).val < k+1) =
      insert i (univ.filter (fun j => (ord j).val < k)) := by
    ext j
    have h : (ord j).val = k ↔ j = i := by rw [← e,Fin.val_inj,ord.apply_eq_iff_eq]
    simp only [mem_filter,mem_univ,true_and,mem_insert]
    rw [← h]
    omega
  unfold partialAt
  rw [a,sum_insert (by simp [e]),add_comm]

theorem partialBound {b : Tariff.Size} {l : ℕ} (D : Band b) (ord : I ≃ Fin n)
    (f : I → ℝ) (small : Fintype.card I ≤ b.H)
    (short : ∀ i, Short (D.W l+D.W l) (f i)) (k : ℕ) :
    Short (D.W (l+1)) (partialAt ord f k) := by
  refine (Short.sum _ _ (fun i _ => short i)).up (le_trans ?_ (enlarge D l))
  have h := Nat.mul_le_mul ((card_le_univ
    (univ.filter (fun i => (ord i).val < k))).trans small)
    (show D.W l + D.W l + 1 ≤ 64*D.W l+64 by omega)
  omega

def directions (d : ℕ) : Sign (Fin d) ≃ Fin (d*2) := blocks (Equiv.refl _) face

theorem directionVal (i : Sign (Fin d)) :
    (directions d i).val = i.1.val*2+(face i.2).val := blocks_val _ _ _ _

theorem faceVal (i : Bool) :
    2*((face i).val:ℝ)-1 = sgn i := by
  cases i
  · change 2*((0:ℕ):ℝ)-1 = -1
    norm_num
  · change 2*((1:ℕ):ℝ)-1 = 1
    norm_num

def signsLoop (body : C) := times "coord" (r "d") (times "sign" 2 body)

variable {S : Type} {p : Env S} {a : Point S} {body : C}
theorem allDirections {R : ℕ → Point S → Prop}
    (length : num a "d" = d) (hd : d ≤ p.K) (two : 2 ≤ p.K)
    (start : R 0 a)
    (coord : ∀ (u : Point S) i, i < d → R (i*2) u → R (i*2) (u.set "coord" i))
    (one : ∀ (s : Sign (Fin d)) (u : Point S), R (directions d s).val u →
      num u "coord" = s.1.val → ∃ y, Runs p body (u.set "sign" (face s.2).val) y ∧
        R ((directions d s).val+1) y ∧ num y "coord" = s.1.val) :
    ∃ y, Runs p (signsLoop body) a y ∧ R (d*2) y := by
  refine iterate (R:=fun i => R (i*2)) ?_ hd start ?_
  · rw [reg,length,Nat.floor_natCast]
  intro i hi u h
  let J (j : ℕ) (v : Point S) := R (i*2+j) v ∧ num v "coord" = i
  have init : J 0 (u.set "coord" i) := ⟨coord _ _ hi h,rfl⟩
  have go (j : ℕ) (hj : j < 2) (v : Point S) (g : J j v) :
      ∃ y, Runs p body (v.set "sign" j) y ∧ J (j+1) y := by
    let s : Sign (Fin d) := (⟨i,hi⟩,face.symm ⟨j,hj⟩)
    have f : (face s.2).val = j := congrArg Fin.val (face.apply_symm_apply ⟨j,hj⟩)
    have e : (directions d s).val = i*2+j := by rw [directionVal,f]
    have use := one s v (e.symm ▸ g.1) g.2
    rw [e,f] at use
    exact use
  obtain ⟨y,run,state,_⟩ := iterate (s:="sign") (e:=2) (R:=J) rfl two init go
  exact ⟨y,run,by change R ((i+1)*2) y;rw [Nat.succ_mul];exact state⟩
end

variable {S : Type} {p : Env S} [NeZero p.x.d] {P : One.Input (Fin p.x.d)}
  {w : Fin p.x.d → Raw} {a v : Point S} {t level : ℕ} {z : Fin p.x.d → ℝ}

def exponentAt (P : One.Input (Fin p.x.d)) (z : Fin p.x.d → ℝ) (s : Sign (Fin p.x.d)) :=
  ⌊sgn s.2*z s.1/(plan P).h⌋

theorem smallExponent (lat : (plan P).lattice z)
    (radius : dist₁ z 0 ≤ (plan P).K*(plan P).h) (s : Sign (Fin p.x.d)) :
    (exponentAt (p:=p) P z s).natAbs ≤ (plan P).K := by
  have a : |z s.1| ≤ dist₁ z 0 := by
    simpa [dist₁] using single_le_sum (s:=univ) (f:=fun j => |z j|)
      (fun _ _ => abs_nonneg _) (mem_univ s.1)
  have pos := (plan P).step.1
  have e : ((exponentAt (p:=p) P z s).natAbs:ℝ) ≤ (plan P).K := by
    unfold exponentAt
    rw [Int.cast_natAbs,Int.cast_abs,(plan P).exponent lat,abs_div,abs_mul,abs_of_pos pos,
      show |sgn s.2| = 1 by cases s.2 <;> simp [sgn],one_mul]
    exact (div_le_iff₀ pos).mpr (a.trans radius)
  exact_mod_cast e

theorem prodWidth (level : ℕ) (P : One.Input (Fin p.x.d)) :
    (scaleD p P level).W 1 * (plan P).K ≤ (scaleD p P level).W 2 := by
  let D := scaleD p P level
  refine le_trans ?_ (enlarge D 1)
  rw [mul_comm]
  have e := Nat.mul_le_mul (Nat.le_of_succ_le (Tariff.Signed.fits P).limit)
    (show D.W 1 ≤ 64*D.W 1+64 by omega)
  exact e.trans (by omega)

theorem weightWidth (level : ℕ) (eps : (p.x.eps:ℝ) = P.ε) (lat : (plan P).lattice z)
    (radius : dist₁ z 0 ≤ (plan P).K*(plan P).h) (s : Sign (Fin p.x.d)) :
    Short ((scaleD p P level).W 2) ((plan P).weight s z) :=
  (shortIntPower (baseRatio level eps) (smallExponent lat radius s)).up (prodWidth _ _)

theorem signedMoment {expr : E} (size : Fits (p:=p) P level) (eps : (p.x.eps:ℝ) = P.ε)
    (head : Header p P t w a) (lat : (plan P).lattice z)
    (radius : dist₁ z 0 ≤ (plan P).K*(plan P).h) (s : Sign (Fin p.x.d))
    (e : (val a.mem expr:ℝ)*(plan P).h = sgn s.2*z s.1) :
    ∃ b, Runs p (Signed.signedPower expr) a b ∧ Same a b momentKeys ∧
      (num b "moment":ℝ) = (plan P).weight s z := by
  have ex : (val a.mem expr:ℝ) = (exponentAt (p:=p) P z s:ℝ) := by
    unfold exponentAt
    rw [(plan P).exponent lat,eq_div_iff (plan P).step.1.ne']
    exact e
  exact moment_run head.ratio ex (baseRatio level eps) (smallExponent lat radius s)
    (covers size).2.2.1 ((Nat.le_of_succ_le (Tariff.Signed.fits P).limit).trans size.limits.2)
    (size.high (by decide)) ((prodWidth _ _).trans (size.high (by decide)))

end FixedPoint.Online.Proof.Walk
