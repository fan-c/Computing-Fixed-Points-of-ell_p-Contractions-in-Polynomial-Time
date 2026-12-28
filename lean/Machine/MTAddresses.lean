import Machine.MTBoot

namespace FixedPoint.Binary

open Online
variable {K : ℕ} {s t : Online.State} {m : Mem} {f : Online.Frame} {ts : List Online.Frame}
    {q : Request} {x : Input}


theorem member_mass {A : Type} [Form A] {x : A} {l : List A} (h : x ∈ l) : mass x ≤ mass l := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rw [mass_cons]
    rcases List.mem_cons.mp h with rfl|p
    · omega
    have := ih p
    omega

def writes : Label → String
  | .run (.put a _ _ _ _) | .back a _ _ => a
  | _ => ""

def names := ["limit","d","p","eps","snap"] ++ table.map writes
def static := mass (names.map keyCode) + 4*table.length + 10

theorem named {z : Label} (h : z ∈ table) : writes z ∈ names :=
  List.mem_append_right _ (List.mem_map_of_mem h)

def arena (K : ℕ) := K + Online.width K K (price K solver)

theorem price_le (K : ℕ) : price K solver ≤ arena K := by
  unfold arena Online.width
  have := Nat.le_mul_of_pos_left (price K solver) (Nat.succ_pos (base K K))
  exact this.trans (Nat.le_add_left _ _)
theorem cap_le (K : ℕ) : K ≤ arena K := Nat.le_add_right _ _

def keyRoom (K : ℕ) := static+12*arena K+20

def Keys (K : ℕ) (s : Online.State) :=
  ∀ r ∈ s.mem.heap, mass r.1 ≤ keyRoom K

theorem mass_key {a : String} {i j k : ℕ} (h : a ∈ names)
    (t : mass i ≤ 4*arena K+5) (v : mass j ≤ 4*arena K+5) (w : mass k ≤ 4*arena K+5) :
    mass (⟨a,i,j,k⟩ : Key) ≤ keyRoom K := by
  have p := member_mass (List.mem_map_of_mem (f:=keyCode) h)
  change mass (keyCode a,i,j,k) ≤ _
  rw [mass_pair,mass_pair,mass_pair]
  unfold keyRoom static
  omega

theorem scalar_key {a : String} (h : a ∈ names) :
    mass (⟨a,0,0,0⟩ : Key) ≤ keyRoom K := by
  have t : mass (0:ℕ) ≤ 4*arena K+5 :=
    (mass_nat 0).trans (by rw [Nat.size_zero];omega)
  exact mass_key h t t t

theorem index_room (a : Within m (base K K)) (i : E) (h : nodes i ≤ price K solver) :
    mass ⌊val m i⌋₊ ≤ 4*arena K+5 := by
  have t : ⌊val m i⌋₊ ≤ 2^(Online.width K K (price K solver)) :=
    digitBound ((val_bound a i).up (Nat.mul_le_mul_left _ h)) false
  have z := Nat.size_le_size t
  rw [Nat.size_pow] at z
  have := mass_nat ⌊val m i⌋₊
  unfold arena
  omega

theorem keys_boot (K : ℕ) (x : Input) : Keys K (start K solver x) := by
  intro r hr
  simp only [start,boot,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl <;> apply scalar_key <;>
    apply List.mem_append_left <;> simp

end FixedPoint.Binary
