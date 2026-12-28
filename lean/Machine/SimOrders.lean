import Machine.SimVertex
import Machine.SimMarkScan
import Machine.SimConclusions

/-! Fixed address bijections for the online EAH dialogue. The inner
key varies fastest, followed by the mark, axis and hypothesis. -/
noncomputable section
namespace FixedPoint.Online.Proof.Selection
open RatGame Draft
variable {r₀ ζ : ℝ} {d : ℕ}

def blocks {A B : Type} {m n : ℕ} (a : A ≃ Fin m) (b : B ≃ Fin n) :
    A × B ≃ Fin (m*n) := (Equiv.prodCongr a b).trans finProdFinEquiv

theorem blocks_val {A B : Type} {m n : ℕ} (a : A ≃ Fin m) (b : B ≃ Fin n) (i : A) (j : B) :
    (blocks a b (i,j)).val = (a i).val*n+(b j).val := by
  change (b j).val + n*(a i).val = _
  ac_rfl

def digitsOf (s : Shape r₀ ζ) : s.Key ≃ Fin (dim s) :=
  blocks s.physical finSuccEquivLast.symm

theorem digitsOf_val (s : Shape r₀ ζ) (a : s.Key) :
    (digitsOf s a).val = keyPos s a := by
  rcases a with ⟨i,j⟩
  change (finSuccEquivLast.symm j).val + (s.n+1)*(s.address i).val =
    (s.address i).val*(s.n+1) + s.deg j
  cases j <;> simp [Shape.deg] <;> ac_rfl

def face : Bool ≃ Fin 2 :=
  Equiv.ofBijective (fun b => if b then 1 else 0)
    ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨by intro i j;cases i <;> cases j <;> decide,by simp⟩)

def castOrders {A : Type} [Fintype A] {n : ℕ} (e : A ≃ Fin n) :
    A ≃ Fin (Fintype.card A) :=
  e.trans (finCongr (by simpa using (Fintype.card_congr e).symm))

theorem castOrders_val {A : Type} [Fintype A] {n : ℕ} (e : A ≃ Fin n) (a : A) :
    (castOrders e a).val = (e a).val := rfl

variable [NeZero d] (P : Data (Fin d))

def orders : Games.Orders P :=
  let s := Design.scale P
  let a := Equiv.refl (Fin d)
  let k := digitsOf s.shape
  ⟨(castOrders (blocks a k)).symm,
   (castOrders (blocks (blocks a face) (blocks a (blocks s.markOrder k)))).symm⟩

theorem inner_index (j : Fin d) (k : (Design.scale P).shape.Key) :
    ((orders P).rows.symm (j,k)).val =
      j.val*dim (Design.scale P).shape + keyPos (Design.scale P).shape k := by
  let s := (Design.scale P).shape
  change (digitsOf s k).val + dim s * j.val = j.val*dim s + keyPos s k
  rw [digitsOf_val];ac_rfl

theorem outer_index (h : Hyp (Fin d)) (j : Fin d) (c : (Design.scale P).Mark)
    (k : (Design.scale P).shape.Key) :
    let s := Design.scale P
    let M := Fintype.card s.Mark
    let L := dim s.shape
    ((orders P).cols.symm (h,j,c,k)).val =
      (2*h.1.val+(if h.2 then 1 else 0))*(d*L*M) +
        (j.val*M+s.markNumber c)*L + keyPos s.shape k := by
  rcases h with ⟨i,b⟩
  intro s M L
  change (digitsOf s.shape k).val + L*s.markNumber c + M*L*j.val + d*(M*L)*((face b).val+2*i.val) =
    (2*i.val+(if b then 1 else 0))*(d*L*M) + (j.val*M+s.markNumber c)*L + keyPos s.shape k
  have u : (face b).val = if b then 1 else 0 := by cases b <;> rfl
  rw [u,digitsOf_val]
  ring

end FixedPoint.Online.Proof.Selection
