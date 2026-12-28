import FixedPoint.Scalar

/-! The inverse-rank walk, both dyadic roundings and the transformed
oracle response. Only the selected band branch is executed. -/
noncomputable section
namespace FixedPoint.One
open Scalar Bands
namespace Counting

def go : List Band → ℝ → ℝ → ℝ → Scalar ℝ
  | [],A,B,u => (reg u).div ((reg A).add (reg B))
  | e::es,A,B,u =>
    ((reg boost).mul ((reg e.r).sub (reg e.l))).bind fun diff =>
    ((reg B).div ((reg 1).add (reg diff))).bind fun C =>
    branch (reg u) (((reg A).mul (reg e.a)).add ((reg C).mul (reg e.l)))
      (fun _ => go es A C u)
      (fun _ =>
        branch (((reg A).mul (reg e.b)).add ((reg C).mul ((reg e.r).add (reg diff)))) (reg u)
          (fun _ => ((reg u).sub ((reg C).mul (reg diff))).bind (go es A C))
          (fun _ => (((reg 1).add (reg boost)).mul (reg C)).bind fun D =>
            ((reg u).add ((reg C).mul ((reg boost).mul (reg e.l)))).bind (go es A D)))

theorem go_eq (es : List Band) (A B u : ℝ) :
    (go es A B u).val = inverse es A B u := by
  induction es generalizing A B u with
  | nil => rw [go,inverse];rfl
  | cons e es ih =>
    rw [go,inverse]
    simp only [Scalar.bind,reg,sub,div,add,mul,branch]
    split_ifs <;> exact ih _ _ _

theorem go_ops (es : List Band) (A B u : ℝ) : (go es A B u).ops ≤ 32*(es.length+1) := by
  induction es generalizing A B u with
  | nil => simp [go,reg,div,add]
  | cons e es ih =>
    rw [go,List.length_cons]
    let C := B/(1+boost*(e.r-e.l))
    have h₁ := ih A C u
    have h₂ := ih A C (u-C*(boost*(e.r-e.l)))
    have h₃ := ih A ((1+boost)*C) (u+C*(boost*e.l))
    unfold C at h₁ h₂ h₃
    simp only [Scalar.bind,reg,sub,div,add,mul,branch]
    split_ifs
    · omega
    · dsimp only;omega
    · dsimp only;omega

def index (x : ℝ) : ℕ → Scalar ℝ
  | 0 => branch (reg 1) (reg x) (fun _ => reg 1) (fun _ => reg 0)
  | n+1 =>
    ((reg 2).mul (index x n)).bind fun k =>
    ((reg k).add (reg 1)).bind fun j =>
    branch (reg j) ((pow2 (n+1)).mul (reg x)) (fun _ => reg j) (fun _ => reg k)

theorem index_eq (x : ℝ) (n : ℕ) : (index x n).val = (digits x n:ℝ) := by
  induction n with
  | zero =>
    rw [index,digits]
    simp only [branch,reg]
    split <;> norm_num
  | succ n ih =>
    rw [index,digits]
    simp only [Scalar.bind,reg,add,mul,branch,pow2,ih,Nat.cast_mul,Nat.cast_succ,Nat.cast_zero]
    norm_num
    split <;> simp_all

theorem index_ops (x : ℝ) (n : ℕ) : (index x n).ops ≤ 1+5*n := by
  induction n with
  | zero => simp only [index,branch,reg];split <;> simp
  | succ n ih =>
    rw [index]
    simp only [Scalar.bind,reg,add,mul,branch,pow2]
    split <;> simp only <;> omega

def rounded (n : ℕ) (x : ℝ) := (index x n).div (pow2 n)

theorem rounded_eq (n : ℕ) {x : ℝ} (h : x ∈ Set.Icc (0:ℝ) 1) :
    (rounded n x).val = (⌊(2:ℝ)^n*x⌋₊:ℝ)/(2:ℝ)^n := by
  simp only [rounded,div,pow2,index_eq,digits_floor h]

theorem rounded_ops (n : ℕ) (x : ℝ) : (rounded n x).ops ≤ 8*(n+1) := by
  simp only [rounded,div,pow2]
  have := index_ops x n
  omega

variable {J : Type} [Fintype J] {P : Input J} {p : J → Law (Fin P.mesh)} {t : ℕ}
    (s : Bands.Memory P p t)

def physical (z : J → ℝ) :=
  table fun j => (Scalar.clip (reg (z j))).bind (go (s.es j) (1/2) (1/2))

theorem physical_eq (z : J → ℝ) : (physical s z).val = s.read (One.clip z) := by
  funext j
  exact go_eq _ _ _ _

theorem physical_ops (z : J → ℝ) :
    (physical s z).ops ≤ Fintype.card J * (2 + 32*(t+1)) := by
  apply table_ops
  intro j
  have h := go_ops (s.es j) (1/2) (1/2) (unit (z j))
  rw [s.size] at h
  exact Nat.add_le_add_left h 2

def chooseGrid (n : ℕ) (x : J → ℝ) := table fun j => rounded n (x j)

theorem grid_eq (n : ℕ) {x : J → ℝ} (hx : InCube x) :
    (chooseGrid n x).val = roundTo n x :=
  funext fun j => rounded_eq n (hx j)

theorem grid_ops (n : ℕ) (x : J → ℝ) :
    (chooseGrid n x).ops ≤ Fintype.card J * (8*(n+1)) :=
  table_ops fun j => rounded_ops n (x j)

def finishAxis (n : ℕ) (γ z x y : ℝ) :=
  ((reg 1).sub (reg γ)).bind fun δ =>
    ((Scalar.clip (reg z)).add ((((reg δ).mul (reg y)).sub (reg x)).div (reg 2))).clip.bind
      (rounded n)

theorem finish_eq (n : ℕ) (γ z x y : ℝ) :
    (finishAxis n γ z x y).val =
    (⌊(2:ℝ)^n*unit (unit z + ((1-γ)*y-x)/2)⌋₊:ℝ)/(2:ℝ)^n :=
  rounded_eq n ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem finish_ops (n : ℕ) (γ z x y : ℝ) :
    (finishAxis n γ z x y).ops ≤ 9+8*(n+1) := by
  simp only [finishAxis,Scalar.bind,reg,sub,add,mul,div,Scalar.clip]
  have h := rounded_ops n (unit (unit z + ((1-γ)*y-x)/2))
  unfold unit at h
  omega

def response (a : Evaluator P) (η : ℝ) (z : J → ℝ) :=
  let b := bits (Fintype.card J) η
  (physical s z).bind fun x =>
    (chooseGrid b x).bind fun u =>
      let y := a.read b u
      table fun j => finishAxis b P.γ (z j) (x j) (y j)

theorem response_eq (a : Evaluator P) (η : ℝ) (z : J → ℝ) :
    (response s a η z).val = s.query a η z := by
  have hc : InCube (s.read (One.clip z)) := by
    rw [s.read_eq (clipped z)];exact phys_cube p (clipped z)
  funext j
  simp only [response,Scalar.bind,physical_eq,grid_eq _ hc,table,finish_eq]
  rfl

theorem response_ops (a : Evaluator P) (η : ℝ) (z : J → ℝ) :
    (response s a η z).ops ≤ 32 + Fintype.card J *
      (32*(t+1) + 2*(8*(bits (Fintype.card J) η+1)) + 32) := by
  let b := bits (Fintype.card J) η
  let x := (physical s z).val
  let y := a.read b (chooseGrid b x).val
  have hf := table_ops fun j => finish_ops b P.γ (z j) (x j) (y j)
  refine (Nat.add_le_add (physical_ops s z) (Nat.add_le_add (grid_ops b x) hf)).trans ?_
  unfold b
  ring_nf
  omega

variable [Nonempty J]

def oracle (a : Evaluator P) :
    Oracle (transformed P.discounted p) (P.settings p).h P.δ :=
  {s.oracle a with
    eval := fun z => (response s a P.precision z).val
    cube := fun z => by rw [response_eq];exact (s.oracle a).cube z
    error := fun z => by rw [response_eq];exact (s.oracle a).error z}

theorem oracle_eq (a : Evaluator P) :
    oracle s a = a.oracle p (P.settings p).pos P.delta.1 := by
  have ext {G : Map J} {h δ : ℝ} (o r : Oracle G h δ)
      (e : o.eval = r.eval) (v : o.ν = r.ν) : o = r := by
    cases o;cases r;cases e;cases v;rfl
  exact ext _ _ ((funext (response_eq s a P.precision)).trans (s.query_eq a P.precision)) rfl

end Counting
end FixedPoint.One
