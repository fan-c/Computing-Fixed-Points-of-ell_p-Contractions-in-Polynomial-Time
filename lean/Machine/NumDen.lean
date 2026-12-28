import Machine.NumSums

noncomputable section
namespace FixedPoint.Online.Proof.Walk
open One One.Paper Bits.Signed Tariff.Signed.Tape Cells Selection Bits Finset
variable {S : Type} {p : Env S} [NeZero p.x.d] {P : One.Input (Fin p.x.d)}
  {w : Fin p.x.d → Raw} {a v : Point S} {t level : ℕ}

variable {n : ℕ} {s : Layer (p:=p) P w n}
  {ord : s.c.A ≃ Fin (Fintype.card s.c.A)} {j : Sign (Fin p.x.d)}

structure Prior (a : Point S) (s : Layer (p:=p) P w n)
    (ord : s.c.A ≃ Fin (Fintype.card s.c.A)) : Prop where
  size : num a "size" = Fintype.card s.c.A
  mass : ∀ i, (Cells.mass a (ord i).val:ℝ) = s.c.μ.w i
  old : ∀ i j, (Cells.old a (ord i).val j.val:ℝ)*(plan P).h = s.c.z i j

theorem orderRows (e : Holds a (plan P).h s.c.μ s.c.z) :
    ∃ ord, Prior (p:=p) a s ord := by
  have sz := e.count
  obtain ⟨l,g,all⟩ := e
  have bij : Function.Bijective l.get :=
    ⟨fun _ _ h => g.nodup.get_inj_iff.mp h, fun k => List.mem_iff_get.mp (all k)⟩
  let f := (Equiv.ofBijective _ bij).symm
  have ent (i) : l[(f i).val]? = some i := by
    rw [List.getElem?_eq_getElem (f i).isLt]
    exact congrArg some (f.symm_apply_apply i)
  exact ⟨castOrders f,sz,fun i => (g.atRow _ i (ent i)).1,
    fun i => (g.atRow _ i (ent i)).2⟩

theorem Prior.frame {keys : List String} (h : Prior (p:=p) a s ord) (z : Same a v keys)
    (k : ∀ i ∈ ["size","1/mass","2/old"], i ∉ keys) : Prior (p:=p) v s ord := by
  refine ⟨(z.num "size" (k _ (by decide))).trans h.size,?_,?_⟩
  · intro i;unfold Cells.mass;rw [z.cell _ (k _ (by decide))];exact h.mass i
  · intro i j;unfold Cells.old;rw [z.cell _ (k _ (by decide))];exact h.old i j

def portion (s : Layer (p:=p) P w n) (j : Sign (Fin p.x.d)) (i : s.c.A) :=
  s.c.μ.w i * (plan P).weight j (s.c.z i)

def denVal (s : Layer (p:=p) P w n) (j : Sign (Fin p.x.d)) :=
  s.c.μ.avg (fun i => (plan P).weight j (s.c.z i))

theorem portionWidth (level : ℕ) (eps : (p.x.eps:ℝ) = P.ε)
    (stock : Stock P w t) (hn : n < (plan P).K)
    (ord : s.c.A ≃ Fin (Fintype.card s.c.A)) (j : Sign (Fin p.x.d)) (k : ℕ) :
    Short ((scaleD p P level).W 6) (partialAt ord (portion (p:=p) s j) k) := by
  apply partialBound (l:=5) _ _ _ (cloudLimit s)
  intro i
  exact (massWidth level eps s hn.le stock i).mul
    ((weightWidth level eps (s.grid i) (inCloud s hn.le i) j).up
      ((scaleD p P level).mono (by decide)))

def atomKeys := ["atom","sum"] ++ momentKeys
def atomExpr := (2*r "sign"-1)*Signed.old (r "atom") (r "coord")
def atomCode := block [Signed.signedPower atomExpr, inc "sum" (Signed.mass (r "atom")*r "moment")]
def sumCode : List C := [set "sum" 0,times "atom" (r "size") atomCode]

theorem denSum (size : Fits (p:=p) P level) (eps : (p.x.eps:ℝ) = P.ε)
    (stock : Stock P w t) (hn : n < (plan P).K)
    (head : Header p P t w a) (prior : Prior (p:=p) a s ord)
    (x : num a "coord" = j.1.val) (y : num a "sign" = (face j.2).val) :
    ∃ b, Front p sumCode a b ∧ Same a b atomKeys ∧ (num b "sum":ℝ) = denVal (p:=p) s j ∧
      Short ((scaleD p P level).W 6) (denVal (p:=p) s j) := by
  let H := partialAt ord (portion (p:=p) s j)
  let R (k : ℕ) (b : Point S) := Same a b atomKeys ∧ (num b "sum":ℝ) = H k
  let z := a.set "sum" 0
  have st : Runs p (set "sum" 0) a z := .set rfl (fit_zero _)
  have start : R 0 z := ⟨(Same.refl a).set (by decide) _,by
    rw [show num z "sum" = 0 from rfl,Rat.cast_zero];exact (partialZero _ _).symm⟩
  have len : ⌊val z.mem (r "size")⌋₊ = Fintype.card s.c.A := by
    change ⌊num a "size"⌋₊ = _
    rw [prior.size,Nat.floor_natCast]
  have width (k : ℕ) : Short ((scaleD p P level).W 6) (H k) :=
    portionWidth level eps stock hn ord j k
  have body (k : ℕ) (hk : k < Fintype.card s.c.A) (u : Point S) (pre : R k u) :
      ∃ v, Runs p atomCode (u.set "atom" k) v ∧ R (k+1) v := by
    let i := ord.symm ⟨k,hk⟩
    have ix : (ord i).val = k := congrArg Fin.val (ord.apply_symm_apply _)
    let b := u.set "atom" k
    have fr : Same a b atomKeys := pre.1.set (by decide) _
    have expr : (val b.mem atomExpr:ℝ)*(plan P).h = sgn j.2*s.c.z i j.1 := by
      change (((2*num b "sign"-1)*cell b "2/old" ⌊(k:ℚ)⌋₊ ⌊num b "coord"⌋₊:ℚ):ℝ)*_ = _
      rw [fr.num _ (by decide),fr.num _ (by decide),fr.cell _ (by decide),x,y,
        Nat.floor_natCast,Nat.floor_natCast,Rat.cast_mul,Rat.cast_sub,Rat.cast_one,Rat.cast_mul,
        Rat.cast_ofNat,Rat.cast_natCast,faceVal,mul_assoc,← ix]
      exact congrArg (_ * ·) (prior.old i j.1)
    obtain ⟨v,run,eq,mom⟩ := signedMoment size eps (head.frame fr (by decide))
      (s.grid i) (inCloud s hn.le i) j expr
    have kept : Same a v atomKeys := fr.trans (eq.more (by decide))
    let q := num v "sum" + Cells.mass v k*num v "moment"
    have value : (q:ℝ) = H (k+1) := by
      have total : (num v "sum":ℝ) = H k := by rw [eq.num _ (by decide)];exact pre.2
      have mass : (Cells.mass v k:ℝ) = s.c.μ.w i := by
        unfold Cells.mass;rw [kept.cell _ (by decide),← ix];exact prior.mass _
      unfold q
      rw [Rat.cast_add,Rat.cast_mul,total,mass,mom]
      exact (partialMore ord _ i ix).symm
    have ok : bitsOK p.W q := by
      apply fits _ (size.high (by decide : 6 ≤ 32))
      rw [value];exact width _
    refine ⟨v.set "sum" q,run.cons (.cons (.set ?_ ok) .skip),kept.set (by decide) _,value⟩
    change num v "sum"+Cells.mass v ⌊num v "atom"⌋₊*num v "moment" = _
    rw [eq.num "atom" (by decide),show num b "atom" = k from rfl,Nat.floor_natCast]
  obtain ⟨v,run,fr,tot⟩ := iterate (R:=R) (s:="atom") len
    ((cloudLimit s).trans size.limits.1) start body
  have last : H (Fintype.card s.c.A) = denVal (p:=p) s j := partialLast ord _
  exact ⟨v,.cons st (.cons run .nil),fr,tot.trans last,last ▸ width _⟩

def denKeys := ["coord","sign","2/den"] ++ atomKeys
def fillDen := block (sumCode ++ [put₂ "den" (r "coord") (r "sign") (r "sum")])

def DenTable (a : Point S) (s : Layer (p:=p) P w n) (k : ℕ) :=
  ∀ j : Sign (Fin p.x.d), (directions p.x.d j).val < k →
    (cell a "2/den" j.1.val (face j.2).val:ℝ) = denVal (p:=p) s j

theorem denominators (size : Fits (p:=p) P level) (eps : (p.x.eps:ℝ) = P.ε)
    (stock : Stock P w t) (hn : n < (plan P).K)
    (head : Header p P t w a) (prior : Prior (p:=p) a s ord) :
    ∃ b, Runs p Signed.denom a b ∧ Same a b denKeys ∧ DenTable (p:=p) b s (p.x.d*2) := by
  let R (k : ℕ) (v : Point S) := Same a v denKeys ∧ DenTable (p:=p) v s k
  have two : 2 ≤ p.K := by have := size.dims.1;have := NeZero.pos p.x.d;omega
  refine allDirections (body:=fillDen) (R:=R) head.dim (Nat.le_of_succ_le size.dims.1) two
    ⟨Same.refl _,fun _ hl => by omega⟩ (fun _ _ _ g => ⟨g.1.set (by decide) _,g.2⟩) ?_
  intro j u pre coord
  let b := u.set "sign" (face j.2).val
  have fr : Same a b denKeys := pre.1.set (by decide) _
  have c : num b "coord" = j.1.val := coord
  have f : num b "sign" = (face j.2).val := rfl
  obtain ⟨v,m,same,e,small⟩ := denSum size eps stock hn (head.frame fr (by decide))
    (prior.frame fr (by decide)) c f
  let y := v.write ⟨"2/den",j.1.val,(face j.2).val,0⟩ (num v "sum")
  have ok : bitsOK p.W (num v "sum") := fits (e.symm ▸ small) (size.high (by decide))
  have addr := (same.num _ (by decide)).trans c
  have write : Runs p (put₂ "den" (r "coord") (r "sign") (r "sum")) v y := by
    refine Runs.put ?_ ?_ rfl rfl ok
    · rw [reg,addr,Nat.floor_natCast]
    · rw [reg,same.num _ (by decide),f,Nat.floor_natCast]
  refine ⟨y,(m.append (.cons write .nil)).blockRun,
    ⟨(fr.trans (same.more (by decide))).write (by decide) _ _ _,?_⟩,addr⟩
  intro l hl
  by_cases h : l = j
  · subst l
    simp [y,afterWrite,e]
  have ne : (directions p.x.d l).val ≠ (directions p.x.d j).val :=
    fun q => h ((directions _).injective (Fin.ext q))
  have diff : ¬ (("2/den":String) = "2/den" ∧ l.1.val = j.1.val ∧
      (face l.2).val = (face j.2).val) := fun z =>
    h (Prod.ext (Fin.ext z.2.1) (face.injective (Fin.ext z.2.2)))
  unfold y
  rw [afterWrite,if_neg diff,same.cell _ (by decide)]
  exact pre.2 l (by omega)

end FixedPoint.Online.Proof.Walk
