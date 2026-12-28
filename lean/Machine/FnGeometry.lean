import Machine.FnConstants

/-! The preparation code builds only the geometric bands, never the
exponentially many potential interpolation nodes. -/
noncomputable section
namespace FixedPoint.Online.Proof.Selection.Geometry
open Draft Cells
variable {S : Type} {p : Env S} {a b v : Point S} {r₀ ζ : ℝ}
  {s : Shape r₀ ζ} {B w k i : ℕ} {q : ℚ}

def space (w k : ℕ) := w*(k+1)+3
def setupNames := ["half","1/rad","powerBase","powerExp","stretch","powerStep","b","mirror",
  "1/startOf","1/endOf"]

def power := powInto "stretch" (r "q") (r "bands")
def step := set "stretch" (r "stretch"*r "powerBase")

theorem short_power (h : Bits.Short w q) (l : i ≤ k+1) :
    Bits.Short (w*(k+1)) ((q^i:ℚ):ℝ) := by
  rw [Rat.cast_pow]
  exact (h.pow _).up (Nat.mul_le_mul_left _ l)

theorem beginPower (bands : num a "bands" = k) (base : num a "q" = q)
    (short : Bits.Short w q) (fuel : k ≤ p.K) (count : k ≤ p.W) (room : space w k ≤ p.W) :
    ∃ b, Runs p power a b ∧ Same a b ["powerBase","powerExp","stretch","powerStep"] ∧
      num b "stretch" = q^k := by
  let names := ["powerBase","powerExp","stretch","powerStep"]
  let v := ((a.set "powerBase" q).set "powerExp" k).set "stretch" 1
  let R (i : ℕ) (u : Point S) := Same a u names ∧ num u "powerBase" = q ∧ num u "stretch" = q^i
  have init : R 0 v :=
    ⟨(((Same.refl a).set (s:="powerBase") (by decide) _).set
      (s:="powerExp") (by decide) _).set (by decide) _,rfl,by rw [pow_zero];rfl⟩
  have len : ⌊val v.mem (r "powerExp")⌋₊ = k := Nat.floor_natCast _
  have one (i) (hi : i < k) (u : Point S) (pre : R i u) :
      ∃ t, Runs p step (u.set "powerStep" i) t ∧ R (i+1) t := by
    have value : val (u.set "powerStep" i).mem (r "stretch"*r "powerBase") = q^(i+1) := by
      change num u "stretch"*num u "powerBase" = _
      rw [pre.2.2,pre.2.1,pow_succ]
    have small := fits (short_power (k:=k) short (i:=i+1) (by omega))
      (W:=p.W) (by unfold space at room;omega)
    exact ⟨_,Runs.set value small, (pre.1.set (s:="powerStep") (by decide) _).set (by decide) _,
      pre.2.1,rfl⟩
  obtain ⟨u,body,fr,_,res⟩ := iterate (p:=p) (s:="powerStep") (R:=R) len fuel init one
  have wle : w ≤ w*(k+1) := Nat.le_mul_of_pos_right w (Nat.succ_pos k)
  have first : Runs p (set "powerBase" (r "q")) a (a.set "powerBase" q) :=
    .set base (fits short (by unfold space at room;omega))
  have second : Runs p (set "powerExp" (r "bands")) (a.set "powerBase" q)
      ((a.set "powerBase" q).set "powerExp" k) := .set bands (fit_nat count)
  exact ⟨u,first.cons (second.cons (.cons (.set rfl (fit_one _)) (body.cons Runs.skip))),fr,res⟩

def radius (q : ℚ) (k : ℕ) : ℕ → ℚ
  | 0 => 0
  | i+1 => 1/(2*q^(k-i))

def radii := ["b","1/rad","stretch"]
def decValue (q : ℚ) (k i : ℕ) := q^k/q^i

theorem positive {r₀ : ℝ} (rpos : 0 < r₀) (ratio : (q:ℝ) = 1+1/(4*(r₀+1))) : 0 < q := by
  have pos : (0:ℝ) < q := by rw [ratio];positivity
  exact_mod_cast pos

theorem decValue_eq (pos : 0 < q) (le : i ≤ k) :
    decValue q k i = q^(k-i) := (pow_sub₀ _ pos.ne' le).symm

theorem divide_power (pos : 0 < q) (short : Bits.Short w q) (hi : i ≤ k+1) :
    Bits.Short (w*(k+1)) (decValue q k i) := by
  rcases le_or_gt i k with lo|lo
  · rw [decValue_eq pos lo]
    exact short_power short (by omega)
  have id : i = k+1 := by omega
  have value : decValue q k i = q⁻¹ := by
    have nz := pos.ne'
    rw [id,decValue,pow_succ]
    field_simp
  rw [value,Rat.cast_inv]
  exact short.inv.up (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

theorem radius_short (short : Bits.Short w q) (i : ℕ) :
    Bits.Short (1+w*(k+1)) (radius q k i) := by
  cases i with
  | zero =>
    rw [radius,Rat.cast_zero]
    exact Bits.zero.up (Nat.zero_le _)
  | succ j =>
    have two : Bits.Short 1 (2:ℝ) := by simpa using Bits.small (n:=1) (i:=2) (by decide)
    rw [radius,Rat.cast_div,Rat.cast_one,Rat.cast_mul,Rat.cast_ofNat]
    simpa only [zero_add] using Bits.one.div
      (two.mul (short_power (i:=k-j) (k:=k) short (by omega)))

def rad (a : Point S) (i : ℕ) := cell a "1/rad" i 0

def runRadius := block [
  put "rad" (r "b"+1) (1/(2*r "stretch")),set "stretch" (r "stretch"/r "q")]

structure RState (a : Point S) (q : ℚ) (k i : ℕ) (u : Point S) : Prop where
  same : Same a u radii
  stretch : num u "stretch" = decValue q k i
  values : ∀ j ≤ i, rad u j = radius q k j

theorem initRad (pos : 0 < q) (short : Bits.Short w q) (base : num a "q" = q)
    (start : num a "stretch" = q^k) (len : num a "half" = (k+1:ℕ)) (zero : rad a 0 = 0)
    (fuel : k+1 ≤ p.K) (room : space w k ≤ p.W) :
    ∃ u, Runs p (times "b" (r "half") runRadius) a u ∧ Same a u radii ∧
      ∀ j ≤ k+1, rad u j = radius q k j := by
  have count : ⌊val a.mem (r "half")⌋₊ = k+1 := by rw [reg,len,Nat.floor_natCast]
  have init : RState a q k 0 a := ⟨.refl _,by simp [decValue,start],by simp [radius,zero]⟩
  have one (i : ℕ) (hi : i < k+1) (v : Point S) (r0 : RState a q k i v) :
      ∃ z, Runs p runRadius (v.set "b" i) z ∧ RState a q k (i+1) z := by
    let b := v.set "b" i
    let u := b.write ⟨"1/rad",i+1,0,0⟩ (radius q k (i+1))
    have ind : ⌊val b.mem (r "b"+1)⌋₊ = i+1 := by
      change ⌊(i:ℚ)+1⌋₊ = _
      rw [← Nat.cast_succ,Nat.floor_natCast]
    have term : val b.mem (1/(2*r "stretch")) = radius q k (i+1) := by
      change 1/(2*num v "stretch") = _
      rw [r0.stretch,decValue_eq pos (by omega),radius]
    have putRad : Runs p (put "rad" (r "b"+1) (1/(2*r "stretch"))) b u :=
      .put ind rfl rfl term (fits (radius_short short _) (by unfold space at room;omega))
    have next : Runs p (set "stretch" (r "stretch"/r "q")) u
        (u.set "stretch" (decValue q k (i+1))) := by
      apply Runs.set _ (fits (divide_power pos short (by omega)) (by unfold space at room;omega))
      change num v "stretch"/num v "q" = _
      rw [r0.stretch,r0.same.num _ (by decide),base,decValue,decValue,pow_succ,div_div]
    refine ⟨_,putRad.cons (next.cons Runs.skip),⟨?_,rfl,?_⟩⟩
    · exact ((r0.same.set (s:="b") (by decide) _).write (s:="1/rad") (by decide) _ _ _).set (by decide) _
    intro l le
    unfold rad u b
    rw [afterSet,if_neg (by simp),afterWrite]
    by_cases hv : l=i+1
    · subst l;rw [if_pos (by simp)]
    rw [if_neg (by simp [hv]),afterSet,if_neg (by simp)]
    exact r0.values l (by omega)
  obtain ⟨u,run,fr,_,values⟩ := iterate (p:=p) (s:="b") (R:=RState a q k) count fuel init one
  exact ⟨u,run,fr,values⟩


def mirror (k i : ℕ) := 2*(k+1)-1-i

def locations := ["b","mirror","1/startOf","1/endOf"]

def sides (k : ℕ) (q : ℚ) (a : Point S) (i : ℕ) :=
  left a i = radius q k i ∧ right a i = radius q k (i+1) ∧
  left a (mirror k i) = 1-radius q k (i+1) ∧ right a (mirror k i) = 1-radius q k i

def reflect := block [
  set "mirror" (2*r "half"-1-r "b"),
  put "startOf" (r "b") (at₁ "rad" (r "b")),put "endOf" (r "b") (at₁ "rad" (r "b"+1)),
  put "startOf" (r "mirror") (1-at₁ "rad" (r "b"+1)),
  put "endOf" (r "mirror") (1-at₁ "rad" (r "b"))]

def savePair (a : Point S) (j : ℕ) (x y : ℚ) :=
  (a.write ⟨"1/startOf",j,0,0⟩ x).write ⟨"1/endOf",j,0,0⟩ y

theorem left_save (a : Point S) (j : ℕ) (x y : ℚ) (l : ℕ) :
    left (savePair a j x y) l = if l=j then x else left a l := by
  simp [left,savePair,afterWrite]

theorem right_save (a : Point S) (j : ℕ) (x y : ℚ) (l : ℕ) :
    right (savePair a j x y) l = if l=j then y else right a l := by
  simp [right,savePair,afterWrite]

theorem pair_frame (h : Same a b locations) (j : ℕ) (x y : ℚ) :
    Same a (savePair b j x y) locations :=
  (h.write (s:="1/startOf") (by decide) _ _ _).write (by decide) _ _ _

theorem saveRadius (short : Bits.Short w q) (room : space w k ≤ p.W) (i : ℕ) :
    bitsOK p.W (radius q k i) ∧ bitsOK p.W (1-radius q k i) := by
  have r := radius_short (k:=k) short i
  have s := Bits.one.sub r
  refine ⟨fits r (by unfold space at room;omega), fits ?_ (show 0+(1+w*(k+1))+1 ≤ p.W by
    unfold space at room;omega)⟩
  rw [Rat.cast_sub,Rat.cast_one];exact s

theorem reflectRows (short : Bits.Short w q) (len : num a "half" = (k+1:ℕ))
    (table : ∀ j ≤ k+1, rad a j = radius q k j)
    (fuel : k+1 ≤ p.K) (width : 2*(k+1) ≤ p.W) (room : space w k ≤ p.W) :
    ∃ v, Runs p (times "b" (r "half") reflect) a v ∧ Same a v locations ∧
      ∀ j < k+1, sides k q v j := by
  let R (i : ℕ) (u : Point S) := Same a u locations ∧ ∀ j < i, sides k q u j
  have count : ⌊val a.mem (r "half")⌋₊ = k+1 := by rw [reg,len,Nat.floor_natCast]
  apply iterate (R:=R) (p:=p) count fuel ⟨.refl _,by simp⟩
  rintro i hi u ⟨fr,h⟩
  let l := mirror k i
  let x := radius q k i
  let y := radius q k (i+1)
  let z := (u.set "b" i).set "mirror" l
  let c := savePair z i x y
  let d := savePair c l (1-y) (1-x)
  have v : val (u.set "b" i).mem (2*r "half"-1-r "b") = (l:ℚ) := by
    change 2*num u "half"-1-(i:ℚ) = _
    rw [fr.num _ (by decide),len]
    unfold l mirror
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
  have write : Runs p (set "mirror" (2*r "half"-1-r "b")) (u.set "b" i) z :=
    Runs.set v (fit_nat (by unfold l mirror;omega))
  have iok : ⌊val z.mem (r "b")⌋₊ = i := Nat.floor_natCast _
  have lok : ⌊val c.mem (r "mirror")⌋₊ = l := Nat.floor_natCast _
  have rx : val z.mem (at₁ "rad" (r "b")) = x := by
    change cell u "1/rad" ⌊(i:ℚ)⌋₊ 0 = _
    rw [Nat.floor_natCast,fr.cell _ (by decide)]
    exact table _ (by omega)
  have ry : val z.mem (at₁ "rad" (r "b"+1)) = y := by
    change cell u "1/rad" ⌊(i:ℚ)+1⌋₊ 0 = _
    rw [← Nat.cast_succ,Nat.floor_natCast,fr.cell _ (by decide)]
    exact table _ (by omega)
  have suby : val c.mem (1-at₁ "rad" (r "b"+1)) = 1-y := congrArg (fun t : ℚ => 1-t) ry
  have subx : val c.mem (1-at₁ "rad" (r "b")) = 1-x := congrArg (fun t : ℚ => 1-t) rx
  have xok := saveRadius short room i
  have yok := saveRadius short room (i+1)
  refine ⟨d,.cons write (.cons (.put iok rfl rfl rx xok.1)
    (.cons (.put iok rfl rfl ry yok.1) (.cons (.put lok rfl rfl suby yok.2)
    (.cons (.put lok rfl rfl subx xok.2) .skip)))),?_,?_⟩
  · exact pair_frame (pair_frame ((fr.set (s:="b") (by decide) _).set (by decide) _) _ _ _) _ _ _
  intro j hj
  have gt : i < l := by unfold l mirror;omega
  unfold sides d c
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with lt|eq
  · have cut : l < mirror k j := by unfold l mirror;omega
    simp only [left_save,right_save,if_neg lt.ne,if_neg (lt.trans gt).ne,
      if_neg cut.ne',if_neg (gt.trans cut).ne']
    exact h j lt
  · subst j
    simp only [left_save,right_save,if_neg gt.ne,if_true]
    exact ⟨rfl,rfl,by simp [l,y],by simp [l,x]⟩


theorem setup (bands : num a "bands" = k) (base : num a "q" = q)
    (short : Bits.Short w q) (pos : 0 < q) (fuel : k+1 ≤ p.K)
    (width : 2*(k+1) ≤ p.W) (room : space w k ≤ p.W) :
    ∃ b, Runs p Finite.preparePieces a b ∧ Same a b setupNames ∧
      num b "half" = (k+1:ℕ) ∧ ∀ j < k+1, sides k q b j := by
  let z := a.set "half" (k+1:ℕ)
  let u := z.write ⟨"1/rad",0,0,0⟩ 0
  have len : Runs p (set "half" (r "bands"+1)) a z := by
    apply Runs.set _ (fit_nat (by omega))
    change num a "bands"+1 = _
    rw [bands,Nat.cast_succ]
  have init : Runs p (put "rad" 0 0) z u := .put rfl rfl rfl rfl (fit_zero _)
  have first : Same a u setupNames :=
    ((Same.refl a).set (s:="half") (by decide) _).write (by decide) _ _ _
  obtain ⟨v,pr,fv,pow⟩ := beginPower (p:=p) (a:=u) bands base short (by omega) (by omega) room
  have hv : num v "half" = (k+1:ℕ) := fv.num _ (by decide)
  have zero : rad v 0 = 0 := fv.cell _ (by decide) _ _
  obtain ⟨t,rr,ft,rads⟩ := initRad (p:=p) pos short ((fv.num _ (by decide)).trans base)
    pow hv zero fuel room
  have ht := (ft.num _ (by decide)).trans hv
  obtain ⟨b,rf,fb,res⟩ := reflectRows (p:=p) short ht rads fuel width room
  refine ⟨b,len.cons (init.cons (pr.cons (rr.cons (rf.cons Runs.skip)))),?_,
    (fb.num _ (by decide)).trans ht,res⟩
  exact first.trans ((fv.more (by simp [setupNames])).trans
    ((ft.more (by simp [radii,setupNames])).trans (fb.more (by simp [locations,setupNames]))))

theorem bands_eq (D : Span) (ratio : (q:ℝ) = 1+1/(4*(r₀+1))) (j : Fin (s.k+1)) :
    (D.b-D.a) * radius q s.k (s.halfAddress j) = s.inn D j ∧
    (D.b-D.a) * radius q s.k (s.halfAddress j+1) = s.out D j := by
  have right (i : ℕ) :
      (D.b-D.a) * radius q s.k (i+1) = Shape.rad D r₀ (s.k-i) := by
    rw [radius,Rat.cast_div,Rat.cast_one,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_pow,ratio,
        Shape.rad,Shape.μ]
    ring
  by_cases eq : j.val = 0
  · rw [Shape.halfAddress,if_pos eq,Shape.inn,if_pos eq,Shape.out,if_pos eq,right,Nat.sub_zero]
    simp [radius]
  have h := j.isLt
  obtain ⟨v,ev⟩ : ∃ v, s.halfAddress j = v+1 := by
    rw [Shape.halfAddress,if_neg eq]
    exact ⟨s.k-j.val,by omega⟩
  rw [Shape.inn,Shape.out,if_neg eq,if_neg eq,ev,right,right]
  rw [Shape.halfAddress,if_neg eq] at ev
  rw [show s.k-v=j.val by omega,show s.k-(v+1)=j.val-1 by omega]
  exact ⟨rfl,rfl⟩

theorem geometry (D : Span) (ratio : (q:ℝ) = 1+1/(4*(r₀+1))) (short : Bits.Short w q)
    (stored : ∀ j < s.k+1, sides s.k q a j)
    (t : s.Tag) :
    D.a+(D.b-D.a)*left a (s.address t).val = s.a D t ∧
    D.a+(D.b-D.a)*right a (s.address t).val = s.b D t ∧
    Bits.Short (space w s.k) (left a (s.address t).val) ∧
    Bits.Short (space w s.k) (right a (s.address t).val) := by
  rcases t with ⟨side,i⟩
  have bound : s.halfAddress i < s.k+1 := by
    unfold Shape.halfAddress
    split <;> omega
  obtain ⟨l,r,a',b'⟩ := stored _ bound
  obtain ⟨u,v⟩ := bands_eq D ratio i
  cases side
  · change D.a+(D.b-D.a)*left a (s.halfAddress i) = D.a+s.inn D i ∧
      D.a+(D.b-D.a)*right a (s.halfAddress i) = D.a+s.out D i ∧
      Bits.Short _ (left a (s.halfAddress i)) ∧ Bits.Short _ (right a (s.halfAddress i))
    rw [l,r,u,v]
    exact ⟨rfl,rfl,(radius_short short _).up (by unfold space;omega),
      (radius_short short _).up (by unfold space;omega)⟩
  · let m := mirror s.k (s.halfAddress i)
    change D.a+(D.b-D.a)*left a m = D.b-s.out D i ∧
      D.a+(D.b-D.a)*right a m = D.b-s.inn D i ∧
      Bits.Short _ (left a m) ∧ Bits.Short _ (right a m)
    unfold m
    rw [a',b',Rat.cast_sub,Rat.cast_one,Rat.cast_sub,Rat.cast_one]
    exact ⟨by linarith,by linarith,(Bits.one.sub (radius_short short _)).up (by unfold space;omega),
      (Bits.one.sub (radius_short short _)).up (by unfold space;omega)⟩

structure Produced (s : Shape r₀ ζ) (B : ℕ) (a : Point S) : Prop where
  half : num a "half" = (s.k+1:ℕ)
  edges : ∀ D : Span, ∀ t : s.Tag,
    D.a+(D.b-D.a)*left a (s.address t).val = s.a D t ∧
    D.a+(D.b-D.a)*right a (s.address t).val = s.b D t ∧
    Bits.Short B (left a (s.address t).val) ∧ Bits.Short B (right a (s.address t).val)
  bits : s.bits ≤ B

theorem produced_table {D : Span} (h : Produced s B a)
    (count : num b "cells" = s.cells D)
    (half : num b "half" = num a "half")
    (table : ∀ j, left b j = left a j ∧ right b j = right a j) :
    Pieces s D B b := by
  refine ⟨half.trans h.half,count,?_,?_,?_,h.bits⟩
  · intro t
    rw [(table _).1]
    exact (h.edges D t).1
  · intro t
    rw [(table _).2]
    exact (h.edges D t).2.1
  intro t
  rw [(table _).1,(table _).2]
  exact (h.edges D t).2.2


theorem geometryRoom {b : Tariff.Size} (D : Bits.Band b) (len : k+1 ≤ b.H) :
    space (D.W 0) k ≤ D.W 1 := by
  have base := D.low
  have low := b.ample
  have h : b.H ≤ b.H^104+1 := (Nat.le_self_pow (by decide : 104 ≠ 0) _).trans (Nat.le_succ _)
  have t : 2*b.H ≤ (b.H^104+1)^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) h
  refine le_trans ?_ (D.table 0)
  have lower : D.W 0 ≤ D.W 0 * b.H := Nat.le_mul_of_pos_right _ (by omega)
  have upper := Nat.mul_le_mul_left (D.W 0) len
  have e := Nat.mul_le_mul_left (D.W 0) t
  rw [← mul_assoc,mul_comm (D.W 0) 2,mul_assoc] at e
  unfold space
  omega

variable [NeZero p.x.d] {P : Problem (Fin p.x.d)} {level : ℕ}

theorem prepare (size : Games.Fits p P level) (hp : (p.x.p:ℝ) = P.p) :
    let s := (RatGame.Design.scale (RatGame.rounded P p.x.snap)).shape
    let D := Bits.EndFinite.band P (digits p.x) level p.x.snap
    ∀ a : Point S, num a "bands" = s.k → num a "q" = 1+1/(4*p.x.p) →
      ∃ b, Runs p Finite.preparePieces a b ∧ Same a b setupNames ∧ Produced s (D.W 1) b := by
  intro s D a bands base
  let X := RatGame.rounded P p.x.snap
  let b := Tariff.Finite.capacity X
  have f := Tariff.Finite.fits X
  have u : b.H ≤ p.K := (messages b).1.trans ((le_max_left _ _).trans size.1)
  have v : D.W 32 ≤ p.W := (le_max_right _ _).trans size.2
  have width : 2*(s.k+1) ≤ p.W :=
    (Nat.mul_le_mul_left 2 f.tags).trans (((Nat.le_add_left _ 2).trans
      (messages b).2).trans ((le_max_left _ _).trans size.2))
  have four : Bits.Short 2 (4:ℝ) := by simpa using Bits.small (n:=2) (i:=4) (by decide)
  let q := 1+1/(4*p.x.p)
  have short : Bits.Short (D.W 0) (q:ℝ) := by
    have paid := Bits.one.add (Bits.one.div (four.mul (repr_size p.x).1))
    have old : digits p.x ≤ Bits.EndFinite.size P (digits p.x) p.x.snap :=
      Nat.le_add_right _ _
    have h := Nat.le_self_pow (by decide : 104 ≠ 0) b.H
    have l := b.ample
    have bound : 0+(0+(2+digits p.x))+1 ≤ D.W 0 := by
      change _ ≤ b.H^104 + Bits.EndFinite.size P (digits p.x) p.x.snap + 2
      omega
    unfold q
    push_cast
    exact paid.up bound
  have ratio : (q:ℝ) = 1+1/(4*(X.p-1+1)) := by
    unfold q
    push_cast
    rw [hp,sub_add_cancel]
    rfl
  have pos := positive s.hr ratio
  have w := geometryRoom D f.tags
  have bits := (f.search.trans (D.base 1))
  obtain ⟨y,run,keep,half,store⟩ := setup (p:=p) bands base short pos (f.tags.trans u)
    width (w.trans ((D.mono (by decide : 1 ≤ 32)).trans v))
  refine ⟨y,run,keep,⟨half,?_,Nat.le_of_succ_le bits⟩⟩
  intro C t
  obtain ⟨l,r,x,y⟩ := geometry (s:=s) C ratio short store t
  exact ⟨l,r,x.up w,y.up w⟩

end FixedPoint.Online.Proof.Selection.Geometry
