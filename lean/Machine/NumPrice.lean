import Machine.NumDen

noncomputable section
namespace FixedPoint.Online.Proof.Walk
open One One.Paper Bits.Signed Tariff.Signed.Tape Cells Selection Bits Finset
variable {S : Type} {p : Env S} [NeZero p.x.d] {P : One.Input (Fin p.x.d)}
  {w : Fin p.x.d → Raw} {a v : Point S} {t level : ℕ}

variable {n : ℕ} {s : Layer (p:=p) P w n}
  {ord : s.c.A ≃ Fin (Fintype.card s.c.A)} {j : Sign (Fin p.x.d)}

variable {i : CloudStep.Atoms s} {k : ℕ}

theorem DenTable.frame {l : ℕ} {keys : List String} (h : DenTable (p:=p) a s l)
    (z : Same a v keys) (ok : "2/den" ∉ keys) : DenTable (p:=p) v s l := by
  intro j hj
  rw [z.cell _ ok];exact h j hj

def fee (s : Layer (p:=p) P w n) (i : CloudStep.Atoms s) (j : Sign (Fin p.x.d)) :=
  (plan P).weight j (One.pool (plan P).h s.c i) / denVal (p:=p) s j

theorem feeBound (level : ℕ) (eps : (p.x.eps:ℝ) = P.ε)
    (stock : Stock P w t) (hn : n < (plan P).K) (i : CloudStep.Atoms s) (k : ℕ) :
    Short ((scaleD p P level).W 7)
      (partialAt (directions p.x.d) (fee (p:=p) s i) k) := by
  let D := scaleD p P level
  apply partialBound (l:=6)
  · have h := (Tariff.Signed.fits P).axes
    rw [Fintype.card_prod,Fintype.card_bool]
    omega
  intro j
  have num := weightWidth level eps ((plan P).moved_lattice (s.grid i.2) i.1)
    (inPool s hn i) j
  have den := portionWidth (s:=s) level eps stock hn (Fintype.equivFin s.c.A) j
    (Fintype.card s.c.A)
  rw [partialLast] at den
  exact (num.up (D.mono (by decide : 2 ≤ 6))).div den

def RowAt (a : Point S) (s : Layer (p:=p) P w n) (i : CloudStep.Atoms s) (k : ℕ) :=
  ∀ j : Fin p.x.d, (cand a k j.val:ℝ)*(plan P).h = One.pool (plan P).h s.c i j

theorem RowAt.frame {keys : List String} (h : RowAt (p:=p) a s i k)
    (z : Same a v keys) (ok : "2/candidate" ∉ keys) : RowAt (p:=p) v s i k := by
  intro l
  unfold cand
  rw [z.cell _ ok];exact h _

def costKeys := ["coord","sign","price"] ++ momentKeys
def exprCost := (2*r "sign"-1)*Signed.candidate (r "col") (r "coord")
def costCode := block [Signed.signedPower exprCost,
  inc "price" (r "moment"/at₂ "den" (r "coord") (r "sign"))]

theorem tangentSum (size : Fits (p:=p) P level) (eps : (p.x.eps:ℝ) = P.ε)
    (stock : Stock P w t) (hn : n < (plan P).K)
    (head : Header p P t w a) (den : DenTable (p:=p) a s (p.x.d*2))
    (col : num a "col" = k) (row : RowAt (p:=p) a s i k) :
    ∃ v, Front p [set "price" 0,signsLoop costCode] a v ∧ Same a v costKeys ∧
      (num v "price":ℝ) = (plan P).prices s.c i ∧ bitsOK p.W (num v "price") := by
  let H := partialAt (directions p.x.d) (fee (p:=p) s i)
  let R (l : ℕ) (b : Point S) := Same a b costKeys ∧ (num b "price":ℝ) = H l
  let z := a.set "price" 0
  have st : Runs p (set "price" 0) a z := .set rfl (fit_zero _)
  have start : R 0 z := ⟨(Same.refl a).set (by decide) _,by
    rw [show num z "price" = 0 from rfl,Rat.cast_zero];exact (partialZero _ _).symm⟩
  have small (l) : Short ((scaleD p P level).W 7) (H l) :=
    feeBound (s:=s) level eps stock hn i l
  have two : 2 ≤ p.K := by have := size.dims.1;have := NeZero.pos p.x.d;omega
  have run : ∃ b, Runs p (signsLoop costCode) z b ∧ R (p.x.d*2) b := by
    refine allDirections (R:=R) (show num z "d" = p.x.d from head.dim)
      (Nat.le_of_succ_le size.dims.1) two start
      (fun _ _ _ g => ⟨g.1.set (by decide) _,g.2⟩) ?_
    intro j u pre coord
    let b := u.set "sign" (face j.2).val
    have f : Same a b costKeys := pre.1.set (by decide) _
    have ax : num b "coord" = j.1.val := coord
    have sign : num b "sign" = (face j.2).val := rfl
    have expr : (val b.mem exprCost:ℝ)*(plan P).h =
        sgn j.2*One.pool (plan P).h s.c i j.1 := by
      change (((2*num b "sign"-1)*cand b ⌊num b "col"⌋₊ ⌊num b "coord"⌋₊:ℚ):ℝ)*_ = _
      rw [ax,sign,f.num "col" (by decide),col,Nat.floor_natCast,Nat.floor_natCast,
        Rat.cast_mul,Rat.cast_sub,Rat.cast_one,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_natCast,
        faceVal,mul_assoc,row.frame f (by decide)]
    obtain ⟨v,go,fr,mom⟩ := signedMoment size eps (head.frame f (by decide))
      ((plan P).moved_lattice (s.grid i.2) i.1) (inPool s hn i) j expr
    have kept := f.trans (fr.more (by decide))
    let q := num v "price" + num v "moment" / cell v "2/den" j.1.val (face j.2).val
    have value : (q:ℝ) = H ((directions p.x.d j).val+1) := by
      have old : (num v "price":ℝ) = H (directions p.x.d j).val := by
        rw [fr.num _ (by decide)];exact pre.2
      unfold q
      rw [Rat.cast_add,Rat.cast_div,old,mom,den.frame kept (by decide) j (Fin.isLt _)]
      exact (partialMore (directions _) (fee (p:=p) s i) j rfl).symm
    have ok : bitsOK p.W q := by
      apply fits _ (size.high (by decide : 7 ≤ 32))
      rw [value];exact small _
    have cc := (fr.num "coord" (by decide)).trans ax
    refine ⟨v.set "price" q,go.cons (.cons (.set ?_ ok) .skip),
      ⟨kept.set (by decide) _,value⟩,cc⟩
    change num v "price" + num v "moment" / cell v "2/den" ⌊num v "coord"⌋₊
      ⌊num v "sign"⌋₊ = _
    rw [cc,fr.num "sign" (by decide),sign,Nat.floor_natCast,Nat.floor_natCast]
  obtain ⟨v,run,fr,tot⟩ := run
  have last : H (p.x.d*2) = (plan P).prices s.c i := partialLast _ _
  refine ⟨v,.cons st (.cons run .nil),fr,tot.trans last,?_⟩
  apply fits _ (size.high (by decide : 7 ≤ 32))
  rw [tot];exact small _

theorem tangent (size : Fits (p:=p) P level) (eps : (p.x.eps:ℝ) = P.ε)
    (stock : Stock P w t) (hn : n < (plan P).K)
    (head : Header p P t w a) (den : DenTable (p:=p) a s (p.x.d*2))
    (col : num a "col" = k) (row : RowAt (p:=p) a s i k) :
    ∃ v, Runs p Signed.tangent a v ∧ Same a v ("1/cost"::costKeys) ∧
      (Cells.price v k:ℝ) = (plan P).prices s.c i ∧ bitsOK p.W (Cells.price v k) ∧
      ∀ l, l ≠ k → Cells.price v l = Cells.price a l := by
  obtain ⟨v,run,fr,e,ok⟩ := tangentSum size eps stock hn head den col row
  let y := v.write ⟨"1/cost",k,0,0⟩ (num v "price")
  have write : Runs p (put "cost" (r "col") (r "price")) v y := by
    refine Runs.put ?_ rfl rfl rfl ok
    rw [reg,fr.num _ (by decide),col,Nat.floor_natCast]
  refine ⟨y,(run.append (.cons write .nil)).blockRun,(fr.more (by decide)).write
    (by decide) _ _ _,?_,?_,?_⟩
  · simp [Cells.price,y,afterWrite,e]
  · simpa [Cells.price,y,afterWrite] using ok
  · intro l ne
    simp [Cells.price,y,afterWrite,ne,fr.cell _ (by decide : "1/cost" ∉ costKeys)]

end FixedPoint.Online.Proof.Walk
