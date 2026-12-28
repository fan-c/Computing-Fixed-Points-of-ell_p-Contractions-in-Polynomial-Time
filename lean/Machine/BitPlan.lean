import Machine.BitSteps

/-! Width-indexed programs. An export is a typed list of references,
not an assertion that an arbitrary value of bounded size is available.
The rebase rule needs the actual references and a separate size proof.
Only that list is visible to the restarted program. -/
noncomputable section
namespace FixedPoint.Bits
open Tariff

structure Band (b : Size) where
  W : ℕ → ℕ
  low : b.H ≤ W 0
  mono : Monotone W
  table : ∀ i, W i * (b.H^104+1)^2 ≤ W (i+1)

variable {b : Size} {D : Band b} {R S : Ports} {i j t n k m l q c e d : ℕ}
  {P Q : Ports → Type}

theorem Band.base (B : Band b) (i : ℕ) : b.H ≤ B.W i :=
  B.low.trans (B.mono (Nat.zero_le _))

def includeIn {v w : ℕ} (h : v ≤ w) : frame v ⊑ₚ frame w := fun p => ⟨p.down.up h⟩

abbrev API := ℕ → ℕ → Service

/-- A backend must justify every answer at the prescribed width, for
every submitted frame fitting its input cap. -/
def Meets (B : Band b) (A : API) :=
  ∀ {i j R P n q l}, A i j R P n q l → fits R (B.W i) →
    ∀ T, frame (B.W j) ⊑ₚ T → Nonempty (P T)

def Packed (B : Band b) (i : ℕ) (P : Ports → Type) :=
  ∀ T, frame (B.W i) ⊑ₚ T → Nonempty (P T)

/-- Pair each live reference with the width proof for that same field.
Neither a numeric lookup nor a search through possible values is used. -/
def Zip (P : Ports → Type) :=
  ∀ R S T : Ports, P R → P S → (∀ {x}, R x → S x → T x) → P T

/-- Input and output ranks are the last two indices. Ordinary sequential
composition charges both subprograms. A restart checks the discarded
peak against the fixed depth 32 before lowering the input width. -/
inductive Code (b : Size) (B : Band b) (A : API) :
    Ports → ℕ → ℕ → ℕ → (Ports → Type) → ℕ → ℕ → Type 1
  | done {R i P} (out : ∀ T, R ⊑ₚ T → P T) : Code b B A R 0 0 0 P i i
  | buildBlock {R i k P} (a : Tariff.Block b R k P) (size : k ≤ 104) :
      Code b B A R (b.H^k) 0 0 P i (i+1)
  | external {R i j n q l P} (a : A i j R P n q l) (up : i ≤ j) :
      Code b B A R n q l P i j
  | inspect {R n q m P i j} {p : Prop} (test : flag p ∈ₚ R)
      (yes : p → Code b B A R n q m P i j) (no : ¬p → Code b B A R n q m P i j) :
      Code b B A R (n+1) q m P i j
  | bind {R n q m c d e P Q i j t} (h : Code b B A R n q m P i j)
      (f : ∀ S, R ⊑ₚ S → P S → Code b B A S c d e Q j t) :
      Code b B A R (n+c) (q+d) (m+e) Q i t
  | reserve {R n q m u v P i j} (a : Code b B A R n q m P i j)
      (hq : q ≤ u) (hl : m ≤ v) : Code b B A R n u v P i j
  | pad {R k n q m P i j} (a : Code b B A R k q m P i j) (h : k ≤ n) :
      Code b B A R n q m P i j
  | up {R n q m P i j t} (a : Code b B A R n q m P i j) (h : j ≤ t) :
      Code b B A R n q m P i t
  | restart {R n q m P Q i j t} (old : P R) (short : Packed B t P) (keep : Zip P)
      (body : ∀ S, P S → Code b B A S n q m Q t j) (le : i ≤ j) (ok : t ≤ j) :
      Code b B A R n q m Q i j
  | reset {R n q m P i j} (a : Code b B A R n q m P i j) (peak : j ≤ 32)
      (h : Packed B i P) (keep : Zip P) : Code b B A R n q m P i i

namespace Code
variable {A : API}

def build (a : Tariff.Block b R k P) (cost : k ≤ 104 := by decide) :
    Code b D A R (b.H^k) 0 0 P i (i+1) := .buildBlock a cost

def table (a : Tariff.Block b R k P)
    (next : ∀ S, R ⊑ₚ S → P S → Code b D A S n q m Q (i+1) j)
    (cost : k ≤ 104 := by decide) : Code b D A R (b.H^k+n) q m Q i j := by
  simpa only [Nat.zero_add] using (build a cost).bind next

def call {u v : ℕ} (a : A i t R P k u v)
    (next : ∀ S, R ⊑ₚ S → P S → Code b D A S n q m Q t j)
    (le : i ≤ t := by omega) : Code b D A R (k+n) (u+q) (v+m) Q i j :=
  (Code.external a le).bind next

def finish (a : Code b D A R n q m P i j) (f : ∀ S, R ⊑ₚ S → P S → Q S)
    (move : ∀ S T, S ⊑ₚ T → Q S → Q T) : Code b D A R n q m Q i j := by
  exact a.bind fun S r p => .done fun T h => move _ _ h (f S r p)

def plain (A : API) : Service := fun R P n q l => Σ i j, A i j R P n q l

def erase (a : Code b D A R n q m P i j) : Run b (plain A) R n q m P := by
  induction a with
  | done out => exact .done (out _ Widen.id)
  | buildBlock a _ => exact Run.build a
  | @external R i j n q l P a _ => exact .call (n:=0) (q:=0) (m:=0) (P:=P) ⟨i,j,a⟩ fun _ _ p => .done p
  | inspect t _ _ u v => exact .inspect t u v
  | bind _ _ u v => exact u.bind v
  | reserve _ h g u => exact .reserve u h g
  | pad _ h u => exact .pad u h
  | up _ _ u | reset _ _ _ _ u => exact u
  | restart t _ _ _ _ _ u => exact u _ t

theorem output (a : Code b D A R n q m P i j) (api : Meets D A) (r : fits R (D.W i)) :
    i ≤ j ∧ Packed D j P := by
  induction a with
  | done p => exact ⟨le_rfl,fun T h => ⟨p T (fun v => h ⟨r v⟩)⟩⟩
  | @buildBlock R i k P a h =>
    refine ⟨Nat.le_succ _,?_⟩
    intro T y
    exact batch a r (D.base _) fun v =>
      ⟨y ⟨v.up ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ (b.grow h)) 2)).trans
        (D.table i))⟩⟩
  | external a h => exact ⟨h,api a r⟩
  | inspect _ _ _ y z => exact Classical.byCases (fun h => y h r) (fun h => z h r)
  | @bind R n q m c d e P Q i j t h f u v =>
    have ans := v (frame (D.W j)) (fun p => ⟨(r p).up (D.mono (u r).1)⟩)
      ((u r).2 _ Widen.id).some (bounded _)
    exact ⟨(u r).1.trans ans.1,ans.2⟩
  | reserve _ _ _ u | pad _ _ u => exact u r
  | up _ h u => exact ⟨(u r).1.trans h,fun _ y => (u r).2 _ (fun z => y ⟨z.down.up (D.mono h)⟩)⟩
  | restart _ h _ _ a _ u => exact ⟨a,(u _ (h _ Widen.id).some (bounded _)).2⟩
  | reset _ _ h _ _ => exact ⟨le_rfl,h⟩

end Code
end FixedPoint.Bits
