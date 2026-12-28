import Machine.FnPartitions

/-! Exact execution of the two adjacent feature calls in the finite
program. Run with lake env lean -DwarningAsError=true InterpolationCheck.lean. -/
noncomputable section
namespace FixedPoint.Online.Proof.Selection
open Draft Cells
variable {S : Type} {p : Env S} {a b u : Point S} {r₀ ζ : ℝ} {s : Shape r₀ ζ}
  {D : Span} {w i n m : ℕ}

def phiVal (a : Point S) (i : ℕ) := cell a "1/phi" i 0
def phiNames := ["1/phi","t"]
def shared := ["site","mix","1/phi","t","base","term","1/vertex","theta","rel","band","lookup"]

theorem Pieces.keep (h : Pieces s D w a) (f : Same a b shared) : Pieces s D w b := by
  refine ⟨(f.num _ (by decide)).trans h.half,(f.num _ (by decide)).trans h.cells,?_,?_,?_,h.bits⟩
  · intro t
    unfold left
    rw [f.cell _ (by decide)]
    exact h.start t
  · intro t
    unfold right
    rw [f.cell _ (by decide)]
    exact h.stop t
  intro t
  unfold left right
  rw [f.cell _ (by decide),f.cell _ (by decide)]
  exact h.narrow t

theorem feature_bound (h : Pieces s D w a) (i : ℕ) (q : s.Key) :
    Bits.Short (termWidth (thetaBits w) s.n) (s.φ₀I D i q) := by
  let t := blockAt s D i
  let y := s.θ D t (s.nodeI D i)
  have b : Bits.Short (thetaBits w) y := by
    have u := ratio_fits h i
    rw [scaled h i] at u
    exact u
  change Bits.Short _ (if q.1 = t then s.massAt y q.2 else 0)
  split
  · unfold Shape.massAt
    cases q.2 with
    | none => exact (b.pow _).up (Nat.le_add_right _ _)
    | some j =>
      change Bits.Short _ (Draft.mass y j.val)
      rw [show Draft.mass y j.val = y^j.val*(1-y) by unfold Draft.mass;rw [pow_succ];ring]
      exact ((b.pow _).up (Nat.mul_le_mul_left _ j.isLt.le)).mul (Bits.one.sub b)
  exact Bits.zero.up (Nat.zero_le _)

def phiRhs (again : Bool) : E :=
  if again then Finite.phi (r "t")+r "mix"*at₁ "vertex" (r "t")
  else (1-r "mix")*at₁ "vertex" (r "t")

def putPhi (again : Bool) := put "phi" (r "t") (phiRhs again)

def rhs (again : Bool) (a : Point S) (i : ℕ) : ℚ :=
  if again then phiVal a i+num a "mix"*values a i else (1-num a "mix")*values a i

structure PhiAt (again : Bool) (a : Point S) (i : ℕ) (u : Point S) : Prop where
  fr : Same a u phiNames
  cells : ∀ j, phiVal u j = if j < i then rhs again a j else phiVal a j

theorem phiRun (again : Bool) (len : num a "S" = n) (room : n ≤ p.K)
    (width : ∀ i < n, bitsOK p.W (rhs again a i)) :
    ∃ b, Runs p (times "t" (r "S") (putPhi again)) a b ∧ Same a b phiNames ∧
      ∀ i < n, phiVal b i = rhs again a i := by
  have count : ⌊val a.mem (r "S")⌋₊ = n := by rw [reg,len,Nat.floor_natCast]
  have init : PhiAt again a 0 a := ⟨.refl _,by simp⟩
  have step (i : ℕ) (hi : i < n) (u : Point S) (h : PhiAt again a i u) :
      ∃ v, Runs p (putPhi again) (u.set "t" i) v ∧ PhiAt again a (i+1) v := by
    let z := u.set "t" i
    have addr : ⌊val z.mem (r "t")⌋₊ = i := Nat.floor_natCast _
    have key : val z.mem (phiRhs again) = rhs again a i := by
      have v : values u i = values a i := h.fr.cell _ (by decide) _ _
      have m := h.fr.num "mix" (by decide)
      cases again
      · change (1-num u "mix")*values u ⌊(i:ℚ)⌋₊ = _
        rw [m,Nat.floor_natCast,v];rfl
      · change phiVal u ⌊(i:ℚ)⌋₊+num u "mix"*values u ⌊(i:ℚ)⌋₊ = _
        rw [Nat.floor_natCast,m,v,h.cells,if_neg (by omega)]
        rfl
    refine ⟨z.write ⟨"1/phi",i,0,0⟩ (rhs again a i),.put addr rfl rfl key (width _ hi),
      ⟨(h.fr.set (s:="t") (by decide) _).write (by decide) _ _ _,?_⟩⟩
    intro j
    have atJ := h.cells j
    unfold phiVal at *
    unfold z
    rw [afterWrite]
    by_cases ji : j = i
    · subst j
      rw [if_pos (by simp),if_pos (by omega)]
    rw [if_neg (by simp [ji]),afterSet,if_neg (by simp),atJ]
    split_ifs <;> first | rfl | omega
  obtain ⟨b,run,result⟩ := iterate (p:=p) (s:="t") count room init step
  exact ⟨b,run,result.fr,fun i hi => by rw [result.cells,if_pos hi]⟩


theorem visitKey (s : Shape r₀ ζ) {P : ℕ → Prop} (h : ∀ k, P (keyPos s k)) :
    ∀ j < dim s, P j := by
  intro j hj
  obtain ⟨k,hk⟩ := (digitsOf s).surjective ⟨j,hj⟩
  have val := congrArg Fin.val hk
  rw [digitsOf_val] at val
  change keyPos s k = j at val
  rw [← val];exact h k

def phiWidth (l m : ℕ) := (0+l+1+m)+(l+m)+1

theorem firstPhi {t : s.Site} {l : ℕ} (h : Pieces s D w a)
    (len : num a "S" = dim s) (room : dim s ≤ p.K) (ratio : (num a "mix":ℝ) = t.t)
    (short : Bits.Short l t.t) (width : phiWidth l (termWidth (thetaBits w) s.n) ≤ p.W)
    (vec : ∀ k, (values a (keyPos s k):ℝ) = s.φ₀I D t.i k) :
    ∃ b, Runs p (times "t" (r "S") (putPhi false)) a b ∧ Same a b phiNames ∧
      ∀ k, (phiVal b (keyPos s k):ℝ) = (1-t.t)*s.φ₀I D t.i k := by
  have value (k) : (rhs false a (keyPos s k):ℝ) = (1-t.t)*s.φ₀I D t.i k := by
    simp [rhs,ratio,vec]
  have paid : ∀ j < dim s, bitsOK p.W (rhs false a j) := by
    refine visitKey s (P:=fun j => bitsOK p.W (rhs false a j)) ?_
    intro k
    apply fits (n:=0+l+1+termWidth (thetaBits w) s.n) _ (by unfold phiWidth at width;omega)
    rw [value]
    exact (Bits.one.sub short).mul (feature_bound h _ _)
  obtain ⟨b,run,fr,v⟩ := phiRun (p:=p) false len room paid
  exact ⟨b,run,fr,fun k => by rw [v _ (key_bound k),value]⟩

theorem secondPhi {t : s.Site} {l : ℕ} (h : Pieces s D w a)
    (len : num a "S" = dim s) (room : dim s ≤ p.K) (ratio : (num a "mix":ℝ) = t.t)
    (short : Bits.Short l t.t) (width : phiWidth l (termWidth (thetaBits w) s.n) ≤ p.W)
    (vec : ∀ k, (values a (keyPos s k):ℝ) = s.φ₀I D (t.i+1) k)
    (saved : ∀ k, (phiVal a (keyPos s k):ℝ) = (1-t.t)*s.φ₀I D t.i k) :
    ∃ b, Runs p (times "t" (r "S") (putPhi true)) a b ∧ Same a b phiNames ∧
      ∀ k, (phiVal b (keyPos s k):ℝ) = s.φI D t k := by
  have value (k) : (rhs true a (keyPos s k):ℝ) = s.φI D t k := by
    simp [rhs,ratio,vec,saved,Shape.φI,Draft.mix]
  have paid : ∀ j < dim s, bitsOK p.W (rhs true a j) := by
    refine visitKey s (P:=fun j => bitsOK p.W (rhs true a j)) ?_
    intro k
    apply fits _ width
    rw [value]
    exact ((Bits.one.sub short).mul (feature_bound h _ _)).add
      (short.mul (feature_bound h _ _))
  obtain ⟨b,run,fr,v⟩ := phiRun (p:=p) true len room paid
  exact ⟨b,run,fr,fun k => by rw [v _ (key_bound k),value]⟩


variable {scale : RatGame.Scale r₀ ζ} {t : scale.shape.Site} {l : ℕ}
  {idx mixAt : E} {q : ℚ}

theorem interp (able : Available p scale w) (table : Pieces scale.shape D w a)
    (degree : num a "degree" = scale.shape.n) (len : num a "S" = dim scale.shape)
    (room : dim scale.shape ≤ p.K) (word : w ≤ p.W)
    (index : val a.mem idx = t.i) (read : val (a.set "site" t.i).mem mixAt = q)
    (weight : (q:ℝ) = t.t) (short : Bits.Short l t.t)
    (width : phiWidth l (termWidth (thetaBits w) scale.shape.n) ≤ p.W) :
    ∃ b, Runs p (Finite.interpolate idx mixAt) a b ∧ Same a b shared ∧
      num b "site" = t.i ∧ num b "mix" = q ∧
      ∀ k, (phiVal b (keyPos scale.shape k):ℝ) = scale.shape.φI D t k := by
  have it : t.i ≤ 2^w := t.limit.le.trans (Nat.pow_le_pow_right (by decide : 0 < 2) table.bits)
  let v := a.set "site" t.i
  let u := v.set "mix" q
  have a1 : Runs p (set "site" idx) a v := by
    apply Runs.set index (fits _ word)
    rw [Rat.cast_natCast];exact Bits.small it
  have a2 : Runs p (set "mix" mixAt) v u := by
    apply Runs.set read (fits (n:=l) _ (by unfold phiWidth at width;omega))
    rw [weight];exact short
  have f0 : Same a u shared := ((Same.refl a).set (s:="site") (by decide) _).set (by decide) _
  have inV : ∀ t ∈ allVertex, t ∈ shared := by simp [allVertex,shared]
  have inP : ∀ t ∈ phiNames, t ∈ shared := by simp [phiNames,shared]
  obtain ⟨b,first,hb,vb⟩ := able.vertex D u (r "site") t.i (table.keep f0) rfl degree len
  have f1 := f0.trans (hb.more inV)
  have len1 := (f1.num "S" (by decide)).trans len
  have wt1 : num b "mix" = q := hb.num _ (by decide)
  have cast1 : (num b "mix":ℝ) = t.t := by rw [wt1,weight]
  obtain ⟨c,part,hc,vc⟩ := firstPhi (p:=p) (t:=t) (table.keep f1) len1 room cast1 short width vb
  have f2 := f1.trans (hc.more inP)
  have site : num c "site" = t.i := (hc.num _ (by decide)).trans (hb.num _ (by decide))
  have plus : val c.mem (r "site"+1) = ((t.i+1:ℕ):ℚ) := by
    change num c "site"+1 = _
    rw [site,Nat.cast_succ]
  obtain ⟨d,second,hd,vd⟩ := able.vertex D c (r "site"+1) (t.i+1) (table.keep f2) plus
    ((f2.num _ (by decide)).trans degree) ((f2.num _ (by decide)).trans len)
  have f3 := f2.trans (hd.more inV)
  have wt2 := (hd.num "mix" (by decide)).trans ((hc.num _ (by decide)).trans wt1)
  have cast2 : (num d "mix":ℝ) = t.t := by rw [wt2,weight]
  have keep (k) : (phiVal d (keyPos scale.shape k):ℝ) = (1-t.t)*scale.shape.φ₀I D t.i k := by
    unfold phiVal
    rw [hd.cell _ (by decide)]
    exact vc k
  obtain ⟨b',last,fr,res⟩ := secondPhi (p:=p) (t:=t) (table.keep f3)
    ((f3.num _ (by decide)).trans len) room cast2 short width vd keep
  exact ⟨b',a1.cons (a2.cons (first.cons (part.cons (second.cons (last.cons Runs.skip))))),
    f3.trans (fr.more inP),(fr.num _ (by decide)).trans ((hd.num _ (by decide)).trans site),
    (fr.num _ (by decide)).trans wt2,res⟩


theorem phiReserve {b : Tariff.Size} (B : Bits.Band b) {n : ℕ} (len : n+1 ≤ b.H) :
    phiWidth (B.W 31) (termWidth (thetaBits (B.W 1)) n) ≤ B.W 32 := by
  have m := (reserve B 1 n len).trans (B.mono (by decide : 1+1 ≤ 31))
  have w := B.base 31
  have low := b.ample
  have big : 6 ≤ (b.H^104+1)^2 := by
    have h := Nat.le_self_pow (by decide : 104 ≠ 0) b.H
    rw [pow_two]
    exact (show 6 ≤ 3*3 by decide).trans (Nat.mul_le_mul (by omega) (by omega))
  have allowed := (Nat.mul_le_mul_left (B.W 31) big).trans (B.table 31)
  change B.W 31 * 6 ≤ B.W 32 at allowed
  unfold phiWidth
  omega

variable [NeZero p.x.d] {P : Problem (Fin p.x.d)} {level : ℕ}

/-- The site index, the stored multiplier, the layer-one geometry,
and the expression reads are the local data obligations of each caller. -/
theorem interpolate (size : Games.Fits p P level) :
    let s := RatGame.Design.scale (RatGame.rounded P p.x.snap)
    let B := Bits.EndFinite.band P (digits p.x) level p.x.snap
    ∀ (D : Span) (t : s.shape.Site) (a : Point S) (idx mixAt : E) (q : ℚ),
    Pieces s.shape D (B.W 1) a →
    num a "degree" = s.shape.n → num a "S" = dim s.shape →
    val a.mem idx = t.i → val (a.set "site" t.i).mem mixAt = q →
    (q:ℝ) = t.t → Bits.Short (B.W 31) t.t →
    ∃ b, Runs p (Finite.interpolate idx mixAt) a b ∧ Same a b shared ∧
      num b "site" = t.i ∧ num b "mix" = q ∧
      ∀ k, (phiVal b (keyPos s.shape k):ℝ) = s.shape.φI D t k := by
  intro s B D t a idx mixAt q table degree len addr value weight short
  let X := RatGame.rounded P p.x.snap
  let b := Tariff.Finite.capacity X
  have f := Tariff.Finite.fits X
  have u : b.H ≤ p.K := (messages b).1.trans ((le_max_left _ _).trans size.1)
  have v : B.W 32 ≤ p.W := (le_max_right _ _).trans size.2
  have dim_eq : dim s.shape = Fintype.card s.shape.Key := by
    simp only [dim,Shape.Key,Shape.Tag,Fintype.card_prod,Fintype.card_bool,
      Fintype.card_fin,Fintype.card_option]
  exact interp (t:=t) (available size) table degree len (dim_eq.le.trans (f.basis.trans u))
    ((B.mono (by decide : 1 ≤ 32)).trans v) addr value weight short ((phiReserve B f.degree).trans v)

end FixedPoint.Online.Proof.Selection
