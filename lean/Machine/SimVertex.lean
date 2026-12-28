import Machine.SimVertexOrder
import Machine.SimMasses

/-! Execution of the complete vertex routine. The final register
contains the simplex of the same physical tag as the mathematical game. -/
noncomputable section
namespace FixedPoint.Online.Proof.Selection
open Cells Draft
variable {S : Type} {p : Env S} {a b u : Point S} {n d base w i : ℕ} {θ : ℝ}
  {r₀ ζ : ℝ} {s : Shape r₀ ζ} {D : Span} {idx : E}

def finalEntry (base d : ℕ) (θ : ℝ) (j : ℕ) :=
  if j = base+d then θ^d else
    if base ≤ j ∧ j < base+d then Draft.mass θ (j-base) else 0

theorem weights (start : num a "base" = base) (angle : (num a "theta" : ℝ) = θ)
    (degree : num a "degree" = d) (len : num a "S" = n) (term : num a "term" = 1)
    (short : Bits.Short w θ) (width : termWidth w d ≤ p.W)
    (dim : n ≤ p.K) (depth : d ≤ p.K) :
    ∃ b, Front p [fill,sweep,lastMass] a b ∧ Same a b tmp ∧
        ∀ j < n, (values b j:ℝ) = finalEntry base d θ j := by
  obtain ⟨u,blanked,f,one,zero⟩ := fill_all (p:=p) len dim
  have prog : Progress a base n θ 0 u := by
    refine ⟨f,by simp [one,term],?_⟩
    intro j hj
    rw [zero j hj,Rat.cast_zero,if_neg (by omega)]
  have len' : ⌊val u.mem (r "degree")⌋₊ = d := by
    rw [reg,f.num _ (by decide),degree,Nat.floor_natCast]
  obtain ⟨v,iter,done⟩ := iterate (p:=p) (R:=Progress a base n θ) (s:="t") len' depth prog
    (fun _ hi _ h => advance start angle short width hi h)
  have addr : ⌊val v.mem (r "base"+r "degree")⌋₊ = base+d := by
    change ⌊num v "base"+num v "degree"⌋₊ = _
    rw [done.same.num _ (by decide),done.same.num _ (by decide),start,degree,← Nat.cast_add,
      Nat.floor_natCast]
  let z := v.write ⟨"1/vertex",base+d,0,0⟩ (num v "term")
  have write : Runs p lastMass v z := by
    refine .put addr rfl rfl rfl (fits ?_ width)
    rw [done.term]
    exact (short.pow _).up (Nat.le_add_right _ _)
  refine ⟨z,.cons blanked (.cons iter (.cons write .nil)),done.same.write (by decide) _ _ _,?_⟩
  intro j hj
  unfold values z finalEntry
  rw [afterWrite]
  by_cases eq : j = base+d
  · rw [if_pos (by simp [eq]),if_pos eq,done.term]
  rw [if_neg (by simp [eq]),if_neg eq]
  exact done.entry j hj

def dim (s : Shape r₀ ζ) := 2*(s.k+1)*(s.n+1)

def keyPos (s : Shape r₀ ζ) (key : s.Key) :=
  (s.address key.1).val*(s.n+1)+s.deg key.2

theorem key_bound (key : s.Key) : keyPos s key < dim s := by
  have le : s.deg key.2 ≤ s.n := by cases key.2 <;> simp [Shape.deg]
  have h := Nat.mul_le_mul_right (s.n+1) (s.address key.1).isLt
  change ((s.address key.1).val+1)*(s.n+1) ≤ dim s at h
  rw [Nat.succ_mul] at h
  unfold keyPos
  omega

theorem key_value (s : Shape r₀ ζ) (D : Span) (i : ℕ) (key : s.Key) :
    let t := blockAt s D i
    finalEntry ((s.address t).val*(s.n+1)) s.n (s.θ D t (s.nodeI D i))
      (keyPos s key) = s.φ₀I D i key := by
  intro t
  let z := s.θ D t (s.nodeI D i)
  change finalEntry _ _ z _ = if key.1 = t then s.massAt z key.2 else 0
  rcases key with ⟨l,k⟩
  simp only [keyPos,finalEntry]
  by_cases eq : l = t
  · subst l
    rw [if_pos rfl]
    cases k with
    | none => simp [Shape.deg,Shape.massAt]
    | some j =>
      simp only [Shape.deg,Option.elim,Shape.massAt]
      rw [if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel_left]
  rw [if_neg eq]
  have le : s.deg k ≤ s.n := by cases k <;> simp [Shape.deg]
  have ne : (s.address l).val ≠ (s.address t).val :=
    fun h => eq (s.address_injective (Fin.ext h))
  have disjoint (i j : ℕ) (h : i < j) : i*(s.n+1)+s.n < j*(s.n+1) := by
    have e := Nat.mul_le_mul_right (s.n+1) (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at e
    omega
  rcases lt_or_gt_of_ne ne with h|h <;> have z0 := disjoint _ _ h <;>
    rw [if_neg (by omega),if_neg (by omega)]

def setBase := set "base" ((r "band")*(r "degree"+1))
def allVertex := ["base","term","t","1/vertex","theta","rel","band","lookup"]

theorem vertex (table : Pieces s D w a) (input : val a.mem idx = i)
    (degree : num a "degree" = s.n) (count : num a "S" = dim s)
    (room : dim s ≤ p.K) (maxWord : dim s ≤ p.W)
    (wide : termWidth (thetaBits w) s.n ≤ p.W) :
    ∃ b, Runs p (Finite.vertex idx) a b ∧ Same a b allVertex ∧
        ∀ key : s.Key, (values b (keyPos s key):ℝ) = s.φ₀I D i key := by
  have n : 2*(s.k+1) ≤ dim s := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have d : s.n+1 ≤ dim s := Nat.le_mul_of_pos_left _ (by positivity)
  obtain ⟨v,first,fr,whereAt,theta⟩ := prefix_program (p:=p) table input
    (n.trans room) (n.trans maxWord) (by unfold termWidth at wide;omega)
  let t := blockAt s D i
  let base := (s.address t).val*(s.n+1)
  let u := (v.set "base" base).set "term" 1
  have dv : num v "degree" = s.n := (fr.num _ (by decide)).trans degree
  have sv : num v "S" = dim s := (fr.num _ (by decide)).trans count
  have addr : base ≤ p.W := (Nat.mul_le_mul_right (s.n+1) (s.address t).isLt.le).trans maxWord
  have basePaid : Runs p setBase v (v.set "base" base) := by
    apply Runs.set _ (fit_nat addr)
    change num v "band" * (num v "degree"+1) = _
    rw [whereAt,dv]
    simp [base,t]
  have init : Runs p (set "term" 1) (v.set "base" base) u :=
    Runs.set rfl (fit_one _)
  have size := ratio_fits table i
  rw [scaled table i] at size
  obtain ⟨b,rest,keep,result⟩ := weights (a:=u) (p:=p) (base:=base) rfl theta
    dv sv rfl size wide room (by omega)
  have frame : Same a v allVertex := fr.more (by simp [vertexNames,allVertex])
  have changed : Same a u allVertex :=
    (frame.set (s:="base") (by decide) _).set (by decide) _
  have last : Same u b allVertex := keep.more (by simp [tmp,allVertex])
  exact ⟨b,(first.append (.cons basePaid (.cons init rest))).blockRun,changed.trans last,
    fun key => (result _ (key_bound key)).trans (key_value s D i key)⟩

end FixedPoint.Online.Proof.Selection
