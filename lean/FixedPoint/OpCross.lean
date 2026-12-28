import FixedPoint.OpBang

noncomputable section
open Finset
namespace FixedPoint.Tariff.Finite

open RatGame RatGame.View Can
variable {J : Type} [Fintype J] [Nonempty J] {P : Data J} {s : Scale (P.p-1) P.z}
  {b : Size} {R U : Ports}

/-- Numeric encoding of a finite tag once its discrete index is known. -/
def indexEq {I : Type} [Fintype I] (i j : I) : Can b R 0 (flag (i = j)) := by
  by_cases t : i = j
  · rw [flag_yes t];exact one
  · rw [flag_no t];exact zero

def crossing {n : ℕ} (m : n ≤ b.H) (p : Fin (n+1) → Prop) [DecidablePred p]
    (l : p 0) (r : ¬p (Fin.last n)) (h : ∀ i, Can b R 24 (flag (p i))) :
    Can b R 34 ((cross p l r).val.val:ℝ) := by
  classical
  let v := fun i : Fin n => p i.castSucc ∧ ¬p i.succ
  let t := (cross p l r).val
  have good : v t := (cross p l r).property
  have minimum (i) (a : v i) : t ≤ i := by
    exact Finset.min'_le (univ.filter v) i (mem_filter.mpr ⟨mem_univ _,a⟩)
  let q := fun i => v i ∧ ¬∃ j, j < i ∧ v j
  have ex : ∃ i, q i :=
    ⟨t,good,fun ⟨i,y,z⟩ => y.not_ge (minimum _ z)⟩
  have e : (Scan.first q ex).val = t :=
    le_antisymm (le_of_not_gt fun bad => (Scan.first q ex).property.2 ⟨_,bad,good⟩)
      (minimum _ (Scan.first q ex).property.1)
  have u (i) : Can b R 26 (flag (v i)) := (h _).conj (h _).flip
  have c : Fintype.card (Fin n) ≤ b.H := by simpa using m
  have earlier (j i : Fin n) : Can b R 3 (flag (j < i)) := by
    have a := (nat (b:=b) (R:=R) _ (j.isLt.le.trans m)).lt (nat _ (i.isLt.le.trans m))
    simpa using a
  have paid (i) : Can b R 32 (flag (q i)) :=
    (u i).conj (existsFlag c (fun j => (earlier j i).conj (u j))).flip
  change Can b R _ (t.val:ℝ)
  rw [← e]
  exact first ex c paid (fun i => i.val.val) (fun i => nat _ (i.val.isLt.le.trans m))

variable {d : State J} {w : View d} [DecidableEq J]

def Matrix (s : Scale (P.p-1) P.z) (w : View d) (x : Key s → ℝ) (R : Ports) :=
  ∀ l j e, w.table s x l j e ∈ₚ R

omit [Nonempty J] [DecidableEq J] in
def payTable (a : Frame b R s w) (x : Key s → ℝ) (given : ∀ i, x i ∈ₚ R) :
    Block b R 61 (Matrix s w x) := by
  have u (l j e) : Can b R 54 (w.table s x l j e) :=
    total a.fits.basis fun k => (a.feature j e k).mul
      (a.atTag j e (fun i => x (l,j,i,k)) (fun i => (read (given _)).up (by decide)))
  exact Block.all a.fits.hyp fun l => Block.all a.fits.dim fun j =>
    Block.all a.fits.edge fun e => (u l j e).save

abbrev Picked (s : Scale (P.p-1) P.z) (k : J → Fin s.N) (R : Ports) :=
  ∀ j, ((k j).val:ℝ) ∈ₚ R

def pick {A : Service} (a : Frame b R s w) (ok : Enough s)
    (x : Key s → ℝ) (hx : (w.box s).inside x) (v : Matrix s w x R) :
    Run b A R (b.H^39) 0 0 (Picked s (w.choose s ok x hx (w.table s x) rfl).val) := by
  let z := w.table s x
  let ξ := fun i : J × Fin (s.N-1) => fun l => z l i.1 (interior s i.2).castSucc
  let y := (w.combine s x hx z rfl).val
  have hc : (Fintype.card (J × Fin (s.N-1)):ℝ) ≤ T s := by simp [T]
  have ready (U : Ports) (g : R ⊑ₚ U) : Bang.Ready b U (T s) ξ := by
    have t : Can b U 2 ((s.N-1:ℕ):ℝ) := by
      rw [Nat.cast_sub s.pos,Nat.cast_one]
      exact ((read (g a.head.count)).sub one).up (by decide)
    exact ⟨by simpa using a.fits.bang,a.fits.hyp,
      (nat _ a.fits.dim).mul t,fun i j => g (v j _ _)⟩
  let n := Flip.flipBudget (Fintype.card (Hyp J)) (T s)
  have it := Bang.iterate (A:=A) ready hc n
  refine Run.pad (it.bind (c:=b.H^37) (d:=0) (e:=0) ?_) ?_
  case refine_2 =>
    have h : n ≤ b.H := a.fits.flips
    have e : (n+1)*b.H^25 ≤ b.H^27 := by
      rw [Nat.succ_mul]
      have v := Nat.mul_le_mul_right (b.H^25) h
      rw [← pow_succ'] at v
      have g := b.pad 26
      have g' := b.pad 25
      norm_num at v g g'
      omega
    exact (Nat.add_le_add_right e _).trans
      ((Nat.le_succ _).trans ((b.join 27 37).trans (b.grow (by decide))))
  intro S rs signs
  have W := Bang.paidW (ready S rs) signs
  have masses (l) : Can b S 14 (y.w l) := (W l).div (total a.fits.hyp W)
  let p := fun j e => w.v s j e = 0 ∨ (w.v s j e ≠ 1 ∧ 0 < pool y z j e)
  have paid (j e) : Can b S 24 (flag (p j e)) := by
    have g := (a.mono rs).point j e
    have u : Can b S 17 (pool y z j e) := avg (μ:=y) a.fits.hyp masses
      (fun l => read (rs (v l j e)))
    exact ((g.eq zero).disj ((g.eq one).flip.conj (zero.lt u))).up (by decide)
  refine Run.build (Block.all a.fits.dim (p:=fun j U =>
    (((w.choose s ok x hx (w.table s x) rfl).val j).val:ℝ) ∈ₚ U) ?_)
  intro j
  exact (crossing (by have := a.fits.edges;omega : s.N ≤ b.H) (p j)
    (Or.inl (s.ends (w.valid j)).1) (by simp [p,View.v,(s.ends (w.valid j)).2]) (paid j)).save

end FixedPoint.Tariff.Finite
