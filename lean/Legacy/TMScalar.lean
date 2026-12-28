import Machine.TMDispatch

noncomputable section
open Finset
namespace FixedPoint.TM
open Bits Tariff
variable {w W n m i : ℕ} {h : Tape} {x y : ℝ}

/-- Correct with any continuation stack and any untouched service stream. -/
structure Expr (W : ℕ) (h : Tape) (n : ℕ) (x : ℝ) where
  ops : List Op
  val : ℚ
  same : (val:ℝ) = x
  limit : work ops ≤ 2*n+1
  correct : ∀ s b, run W ops ⟨h,s,b⟩ = some ⟨h,val::s,b⟩

namespace Expr

def up (a : Expr W h n x) (v : n ≤ m) : Expr W h m x :=
  ⟨a.ops,a.val,a.same,by have := a.limit;omega,a.correct⟩

def load (p : Ref W h x) (u : Short W x) : Expr W h 0 x := by
  let q := p.valid.1.choose
  have e : (q:ℝ) = x := p.valid.1.choose_spec.2
  have g : read W p.offset h = some q := p.valid.1.choose_spec.1
  have s : widthOK W q := fitsWord (e.symm ▸ u)
  exact ⟨[.load p.offset],q,e,by simp [cost],fun _ _ => by simp [run,step,g,push,s]⟩

def lit (d : ℕ) (u : Short W (d:ℝ)) : Expr W h n d := by
  have z : widthOK W d := fitsWord (by simpa using u)
  exact ⟨[.lit d],d,by simp,by simp [cost],fun _ _ => by simp [run,step,push,z]⟩

def bin (a : Expr W h n x) (b : Expr W h m y) (o : Bin)
    (u : Short W (o.act x y)) : Expr W h (n+m+1) (o.act x y) := by
  have e : (opQ o a.val b.val:ℝ) = o.act x y := by rw [opQ_cast,a.same,b.same]
  have z : widthOK W (opQ o a.val b.val) := fitsWord (e.symm ▸ u)
  refine ⟨a.ops ++ b.ops ++ [.bin o],_,e,?_,?_⟩
  · simp only [work_app,work_cons,work_nil,cost];have := a.limit;have := b.limit;omega
  · intro s r;simp [run_app,a.correct,b.correct,run,step,push,z]

def guard {p : Prop} (a : Expr W h n (flag p)) (v : p → Expr W h m x)
    (z : ¬p → Expr W h m x) : Expr W h (n+m+1) x := by
  by_cases t : a.val = 1
  · have e : p := by simpa [flag,t] using a.same.symm
    let b := v e
    refine ⟨a.ops ++ .check true :: b.ops,b.val,b.same,?_,?_⟩
    · simp only [work_app,work_cons,cost];have := a.limit;have := b.limit;omega
    · intro s r;simp [run_app,a.correct,run,step,t,b.correct]
  · have e : ¬p := fun u => t (by exact_mod_cast (show (a.val:ℝ) = 1 by rw [a.same];simp [flag,u]))
    have g : a.val = 0 := by exact_mod_cast (show (a.val:ℝ) = 0 by rw [a.same];simp [flag,e])
    let b := z e
    refine ⟨a.ops ++ .check false :: b.ops,b.val,b.same,?_,?_⟩
    · simp only [work_app,work_cons,cost];have := a.limit;have := b.limit;omega
    · intro s r;simp [run_app,a.correct,run,step,g,b.correct]

def pow (a : Expr W h n x) (d : ℕ)
    (u : ∀ i ≤ d, Short W (x^i)) : Expr W h (n+d+1) (x^d) := by
  have g (i) (e : i ≤ d) : widthOK W (a.val^i) :=
    fitsWord (by rw [Rat.cast_pow,a.same];exact u i e)
  refine ⟨a.ops ++ [.power false d],a.val^d,by rw [Rat.cast_pow,a.same],?_,?_⟩
  · simp only [work_app,work_cons,work_nil,cost];have := a.limit;omega
  · intro s r;simp [run_app,a.correct,run,step,rep_spec g,push,g d le_rfl]

def raised (a : Expr W h n x) (d : ℕ) (b : Expr W h m d)
    (u : ∀ i ≤ d, Short W (x^i)) : Expr W h (n+m+d+1) (x^d) := by
  have g (i) (e : i ≤ d) : widthOK W (a.val^i) :=
    fitsWord (by rw [Rat.cast_pow,a.same];exact u i e)
  have eq : b.val = d := by exact_mod_cast b.same
  refine ⟨a.ops ++ b.ops ++ [.power true d],a.val^d,by rw [Rat.cast_pow,a.same],?_,?_⟩
  · simp only [work_app,work_cons,work_nil,cost];have := a.limit;have := b.limit;omega
  · intro s r;simp [run_app,a.correct,b.correct,run,step,rep_spec g,eq,push,g d le_rfl]

def round (a : Expr W h n x) (t : Bool)
    (u : Short W (Binary.want t x)) : Expr W h (n+1) (Binary.want t x) := by
  have e : ((roundQ t a.val:ℚ):ℝ) = Binary.want t x := by simp [roundQ_cast,a.same]
  have g : widthOK W (roundQ t a.val) := fitsWord (e.symm ▸ u)
  refine ⟨a.ops ++ [.round t],_,e,?_,?_⟩
  · simp only [work_app,work_cons,work_nil,cost];have := a.limit;omega
  · intro s r;simp [run_app,a.correct,run,step,push,g]

/-- Emit a zero followed by one computation and one addition per element.
The induction is over the list of indices. The size proof is for every
partial sum, including the empty one. -/
def reduce {I : Type} [DecidableEq I] (f : I → ℝ) (s : List I) (d : s.Nodup)
    (body : ∀ i ∈ s, Expr W h n (f i))
    (u : ∀ t ⊆ s.toFinset, Short W (∑ i ∈ t, f i)) :
    Expr W h (s.length*(n+2)) (∑ i ∈ s.toFinset, f i) := by
  induction s with
  | nil =>
    have z : Short W (0:ℝ) := by simpa using u ∅ (by simp)
    simpa using (lit (h:=h) (n:=0) 0 (by simpa using z))
  | cons i s ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp d
    have e : i ∉ s.toFinset := by simpa using a
    let p := ih b (fun j g => body j (List.mem_cons_of_mem _ g))
      (fun t ht => u t (fun k hk => by simp only [List.toFinset_cons];exact mem_insert_of_mem (ht hk)))
    have v := u _ (Subset.refl _)
    rw [List.toFinset_cons,sum_insert e] at v ⊢
    exact ((body i (by simp)).bin p .add v).up (by rw [List.length_cons,add_mul];omega)

end Expr

def lower {b : Size} {R : Ports} (a : Steps b R x n)
    (r : fits R w) (g : b.H ≤ w) (ptr : R ⊑ₚ Ref W h) (limit : w*(n+1)^2 ≤ W) :
    Expr W h n x := by
  have save := (scalar a r g).up limit
  induction a with
  | load p => exact .load (ptr p) save
  | digit i _ | index i _ => exact .lit i save
  | binary o a c f z =>
    exact ((f (le_trans (by gcongr;omega) limit) ((scalar a r g).up (le_trans (by gcongr;omega) limit))).bin
      (z (le_trans (by gcongr;omega) limit) ((scalar c r g).up (le_trans (by gcongr;omega) limit))) o save).up
      (by omega)
  | branch a _ _ f v z =>
    exact (f (le_trans (by gcongr;omega) limit)
      ((scalar a r g).up (le_trans (by gcongr;omega) limit))).guard
      (fun e => v e (le_trans (by gcongr;omega) limit) save)
      (fun e => z e (le_trans (by gcongr;omega) limit) save)
  | pad _ g y => exact (y (le_trans (by gcongr) limit) save).up g
  | sum s f n body y =>
    classical
    let aux (i) (e : i ∈ s) : Expr W h n (f i) := by
      have := Nat.le_mul_of_pos_left (n+2) (card_pos.mpr (show s.Nonempty from ⟨i,e⟩))
      have v : w*(n+1)^2 ≤ W := le_trans (by gcongr;omega) limit
      exact y i e v ((scalar (body i e) r g).up v)
    simpa using Expr.reduce f s.toList s.nodup_toList
      (fun i e => aux i (by simpa using e))
      (fun t e => (partSum r g body t (by simpa using e)).up limit)
  | power a d y =>
    exact ((y (le_trans (by gcongr;omega) limit)
      ((scalar a r g).up (le_trans (by gcongr;omega) limit))).pow d
        (fun _ p => (partPower r g a (le_max_left _ _) (le_max_right _ _) p).up limit)).up (by omega)
  | @raised _ n m d a c y z =>
    exact ((y (le_trans (by gcongr;omega) limit)
      ((scalar a r g).up (le_trans (by gcongr;omega) limit))).raised d
        (z (le_trans (by gcongr;omega) limit)
          ((scalar c r g).up (le_trans (by gcongr;omega) limit)))
        (fun _ p => (partPower r g a (le_max_left _ _) (by omega) p).up limit)).up (by omega)
  | @rounding x _ a t v y =>
    have hv := (Binary.run_ok t x b.H v).1
    rw [hv] at save ⊢
    have pos : 1 ≤ (Binary.run t x b.H).ops := by
      rw [Binary.run,Binary.seek]
      have z : 1 ≤ (Binary.probe t x 1).ops := by cases t <;> simp [Binary.probe,Scalar.bind]
      exact z.trans (Nat.le_add_right _ _)
    exact ((y (le_trans (by gcongr;omega) limit)
      ((scalar a r g).up (le_trans (by gcongr;omega) limit))).round t save).up (by omega)

end FixedPoint.TM
