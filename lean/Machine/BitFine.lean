import Machine.BitService

noncomputable section
open Finset
namespace FixedPoint.Tariff.Finite.Machine
open RatGame RatGame.View Can EAH
open Bits (Band API Code Packed frame Short Request Queries)
variable {b : Size} {D : Band b} {R U : Ports}

section
open Bang Flip
variable {H L : Type} [Fintype H] [Nonempty H] [Fintype L] [DecidableEq L]
  {T : ℝ} {ξ : L → H → ℝ}
def iterate {A : API} (t : ∀ S, R ⊑ₚ S → Ready b S T ξ)
    (hc : (Fintype.card L:ℝ) ≤ T) (n : ℕ) :
    Code b D A R ((n+1)*b.H^25) 0 0 (signsIn (spins hc ξ n).val) 4 4 := by
  have small (i : ℕ) : Packed D 4 (signsIn (spins hc ξ i).val) :=
    fun _ h => ⟨fun _ => h ⟨(Bits.test _).up (Nat.zero_le _)⟩⟩
  induction n with
  | zero =>
    rw [zero_add,one_mul]
    have h (i : L) : Can b R 22 (flag ((spins hc ξ 0).val i = true)) := by
      simpa [spins,flag] using (one (b:=b) (R:=R)).up (l:=22) (by decide)
    refine Code.reset (j:=5) ?_ (by decide) (small 0)
      (fun _ _ _ a g z i => z (a i) (g i))
    exact Code.build (Block.all (t R Widen.id).rows (fun i => (h i).save))
  | succ n ih =>
    rw [Nat.succ_mul]
    refine Code.reset (j:=5) ?_ (by decide) (small _)
      (fun _ _ _ a g z i => z (a i) (g i))
    exact ih.bind fun S rs z => Code.build (Block.all (t S rs).rows fun i =>
      (next (t _ rs) hc n z i).save)

end

variable {J : Type} [Fintype J] [Nonempty J] {P : Data J} {s : Scale (P.p-1) P.z}
  {d : State J} {w : View d} {grid : Bool}

variable [DecidableEq J]
def pick {A : API} (a : Frame b R s w) (ok : Enough s)
    (x : Key s → ℝ) (hx : (w.box s).inside x) (v : Matrix s w x R) :
    Code b D A R (b.H^39) 0 0 (Picked s (w.choose s ok x hx (w.table s x) rfl).val) 4 5 := by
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
  have it := iterate (D:=D) (A:=A) ready hc n
  refine Code.pad (it.bind (c:=b.H^37) (d:=0) (e:=0) ?_) ?_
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
  refine Code.build (Block.all a.fits.dim (p:=fun j U =>
    (((w.choose s ok x hx (w.table s x) rfl).val j).val:ℝ) ∈ₚ U) ?_)
  intro j
  exact (crossing (by have := a.fits.edges;omega : s.N ≤ b.H) (p j)
    (Or.inl (s.ends (w.valid j)).1) (by simp [p,View.v,(s.ends (w.valid j)).2]) (paid j)).save


omit [DecidableEq J] in
def fineResponse (a : Frame b R s w) (k : J → Fin s.N)
    (q : Inner.Key s.shape → ℝ) (hq : (Inner.B s.shape).inside q) (given : ∀ i, q i ∈ₚ R) :
    Code b D (Queries P grid) R (b.H^76) 1 0
      (responseData (Inner.rows s.shape (w.v s) (inside s w) (cube s k) (w.proper s k))
        target sample q
        (Inner.answer s.shape (w.v s) (inside s w) (cube s k) (w.proper s k) q hq).val) 7 10 := by
  let C := cell (w.v s) (inside s w) (cube s k) (w.proper s k)
  let u := fun j => (s.shape.respondI (C j) (fun i => q (j,i))).val
  let x := Inner.point s.shape (w.v s) (inside s w) (cube s k) (w.proper s k) u
  have hx := Inner.cube s.shape (w.v s) (inside s w) (cube s k) (w.proper s k) u
  have loc (j) : Local b R s (C j) :=
    ⟨a.fits,a.head,(a.point j _).up (by decide),(a.point j _).up (by decide)⟩
  have point (j) : Can b R 51 (x j) :=
    (loc j).answer _ (fun i => given (j,i)) _ (loc j).physical
  have copy (j) : Can b R 61 (send P grid x j) := by
    unfold send;split
    · exact (point j).snap (hx j) (Nat.le_of_succ_le a.fits.bits) (read a.head.bits)
    · exact (point j).up (by decide)
  let t := fun i : Inner.Key s.shape => s.shape.φI (C i.1) (u i.1) i.2
  have tab : Block b R 66 (fun T =>
      ((∀ j, x j ∈ₚ T) × ∀ j, send P grid x j ∈ₚ T) × ∀ i, t i ∈ₚ T) :=
    ((Block.all a.fits.dim fun j => (point j).save).pair
      (Block.all a.fits.dim fun j => (copy j).save)).pair
        (Block.all a.fits.fine fun i => ((loc i.1).answer _ (fun l => given (i.1,l))
          _ ((loc i.1).feature i.2)).save)
  refine Code.pad (Code.table tab (n:=b.H^74) ?_) ?_
  case refine_2 => exact (Nat.le_succ _).trans ((b.join 66 74).trans (b.grow (by decide)))
  rintro S rs ⟨⟨xx,yy⟩,tt⟩
  refine Code.pad (Code.call (t:=9) (A:=Queries P grid) (Query.point x hx xx yy) (q:=0) (m:=0) (n:=b.H^72) ?_) ?_
  case refine_2 =>
    have e : 1+Fintype.card J ≤ b.H^1 := by
      rw [pow_one];have := a.fits.dim;have := a.fits.d;have := b.ample;omega
    exact (Nat.add_le_add_right e _).trans
      ((Nat.le_succ _).trans ((b.join 1 72).trans (b.grow (by decide))))
  intro T st out
  have u' := a.mono (rs.trans st)
  have v := fun j => st (xx j)
  have g (j) : Can b T 3 (P.residual x j) :=
    ((one.sub (read u'.head.discount)).mul (read (out j))).sub (read (v j))
  let row := Inner.gradient s.shape (w.v s) (inside s w) (cube s k) (w.proper s k) u x (P.residual x)
  have rows (i) : Can b T 21 (row i) :=
    (tangent (u'.point i.1 _) (u'.point i.1 _) (v i.1) (g i.1)).mul (read (st (tt i)))
  have done := ((test u' v out).save).pair
    (((Block.all a.fits.dim fun j => (g j).save).pair (Block.all a.fits.fine fun i =>
      (rows i).save)).pair (zero (b:=b) (R:=T)).save)
  refine Code.pad ((Code.build done).bind (c:=0+1) (d:=0) (e:=0) ?_) ?_
  case refine_2 =>
    change b.H^71+1 ≤ b.H^72
    have d : 64*b.H^71 ≤ b.H^72 := b.pad 71
    have h := pow_pos b.pos 71
    omega
  rintro W tw ⟨decision,⟨gg,rr⟩,z⟩
  have hit : ∀ j, x j ∈ₚ W := fun j => tw (v j)
  refine Code.inspect decision ?_ ?_
  · intro yes
    apply Code.done
    intro Z incl
    simp only [Inner.answer,query,Paid.map]
    split <;> split
    all_goals first | exact (fun j => incl (hit j)) | contradiction | exact ⟨⟨fun j => incl (hit j),fun j => incl (gg j)⟩,incl z,fun k => incl (rr k)⟩
  · intro no
    apply Code.done
    intro Z incl
    simp only [Inner.answer,query,Paid.map]
    split <;> split
    all_goals first | exact ⟨⟨fun j => incl (hit j),fun j => incl (gg j)⟩,incl z,fun k => incl (rr k)⟩ | contradiction | exact (fun j => incl (hit j))


end FixedPoint.Tariff.Finite.Machine
