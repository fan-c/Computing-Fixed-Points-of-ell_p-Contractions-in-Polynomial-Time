import Legacy.TMBounds

noncomputable section
namespace FixedPoint.TM
open Bits Tariff
variable {b : Size} {D : Band b} {R : Ports} {A : API}
    {w n s r j q l c : ℕ} {J : Type} {x : J → ℝ}

structure Entry (D : Band b) (R : Ports) where
  data : Tape
  bound : data.length ≤ 2*span (D.W 32)
  link : R ⊑ₚ Bank D data 0

def singleEntry {x : ℝ} (v : fits (Ports.one x) (D.W 0)) :
    Entry D (Ports.one x) := by
  let a := Vector.singleton ((v (x:=x) ⟨rfl⟩).up (D.mono (Nat.zero_le 32)))
  refine ⟨a.data,by rw [a.len];omega,?_⟩
  intro y p
  exact ⟨p.down.symm ▸ a.atKey (),⟨v p⟩⟩

def pairEntry {x y : ℝ} (v : fits (Ports.pair x y) (D.W 0)) :
    Entry D (Ports.pair x y) := by
  let a := (Vector.singleton ((v (x:=x) (.inl ⟨rfl⟩)).up (D.mono (Nat.zero_le 32)))).pair
    (Vector.singleton ((v (x:=y) (.inr ⟨rfl⟩)).up (D.mono (Nat.zero_le 32))))
  refine ⟨a.data,a.len.le,?_⟩
  intro z p
  refine ⟨?_,⟨v p⟩⟩
  cases p with
  | inl h => rw [h.down];exact a.atKey (.inl ())
  | inr h => rw [h.down];exact a.atKey (.inr ())

variable (a : Job b s r A R x n q l j)

structure Image (a : Job b s r A R x n q l j) where
  input : Entry (scaleBand b s r) R
  built : Build (scaleBand b s r) input.data n j (fun T => ∀ i, x i ∈ₚ T)

def translate (entry : Entry (scaleBand b s r) R) (port : Adapter (scaleBand b s r) A) :
    Image a := ⟨entry,compile a.code a.ext.ideal port entry.link a.depth⟩

namespace Image
variable {a} (z : Image a)

def coord (i : J) : Ref (width b s r 32) z.built.tr.out (x i) :=
  (z.built.emit _ Widen.id i).1

variable [Fintype J]

def addresses := List.ofFn (fun i => (z.coord ((Fintype.equivFin J).symm i)).offset)

def directory := fields (region (width b s r 32) (slots b n)) z.addresses

theorem select (cap : z.built.tr.out.length ≤ region (width b s r 32) (slots b n)) (i : J) :
    let k := region (width b s r 32) (slots b n)
    ∃ q : ℚ, output (width b s r 32) k z.directory (stop z.built.tr)
      (Fintype.equivFin J i).val = some q ∧ (q:ℝ) = x i := by
  intro k
  have ok : (Fintype.equivFin J i).val < z.addresses.length := by
    simp [addresses]
  have eq : z.addresses[(Fintype.equivFin J i).val] = (z.coord i).offset := by
    simp [addresses]
    exact congrArg (fun x => (z.coord x).offset) ((Fintype.equivFin J).symm_apply_apply i)
  obtain ⟨⟨q,e,g⟩,m⟩ := (z.coord i).valid
  refine ⟨q,directory_read ok ?_ ?_,g⟩
  · rw [eq];exact le_trans (Nat.le_add_right _ _) (m.trans cap)
  · rw [eq];exact e

/-- The actual counter of crossed and copied bits plus the primitive
and service tariff. Reading a returned coordinate scans one directory
prefix, the address field, the heap prefix and the rational word. -/
def fee (w N d c : ℕ) (v : Result) :=
  let k := region w N
  v.copies + v.visits*(primitive (stride w N)+(k+2)^(c+1)) + d*(d*k+k+k+span w)

def Executes (c : ℕ) :=
  let w := width b s r 32
  let k := region w (slots b n)
  let d := Fintype.card J
  let init := start z.built.tr
  init.code.length ≤ 2*n*(5+3*k+k*k) ∧ init.bus.length ≤ 2*n*(4*k) ∧
  init.heap.length ≤ 2*span w ∧ z.directory.length = d*k ∧
  ∃ v, drive w k (2*n) init = some v ∧ v.final = stop z.built.tr ∧
    v.visits = work z.built.tr.ops ∧ v.visits ≤ 2*n ∧ v.copies ≤ v.visits*(64*(k+1)^3) ∧
    v.final.heap.length ≤ k ∧ fee w (slots b n) d c v ≤ polynomial b s r c ∧
    ∀ i : J, ∃ q : ℚ, output w k z.directory v.final (Fintype.equivFin J i).val = some q ∧
      (q:ℝ) = x i

theorem bound {d : ℕ} {v : Result} (vd : d ≤ b.H) (vn : v.visits ≤ 2*n)
    (vc : v.copies ≤ v.visits*(64*(region w (slots b n)+1)^3)) :
    fee w (slots b n) d c v ≤ time b w n c := by
  let k := region w (slots b n)
  obtain ⟨z,y,_⟩ := margin b w n
  have f : d ≤ k := vd.trans y
  have e : d*k+k+k+span w ≤ 64*(k+1)^3 := by
    change w < k at z
    unfold span;nlinarith [Nat.mul_le_mul_right k f,Nat.zero_le (k^3)]
  have u : v.copies + v.visits*(primitive (stride w (slots b n))+(k+2)^(c+1)) ≤
      v.visits*visitFee w (slots b n) c := by
    unfold visitFee
    dsimp only
    rw [add_assoc,mul_add _ (64*_)]
    exact Nat.add_le_add_right vc _
  have g : d*(d*k+k+k+span w) ≤ d*visitFee w (slots b n) c :=
    Nat.mul_le_mul_left _ (e.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
  exact (Nat.add_le_add u g).trans (by rw [← add_mul];exact Nat.mul_le_mul_right _ (by omega))

theorem checked (dim : Fintype.card J ≤ b.H) (c : ℕ) : z.Executes c := by
  obtain ⟨m,l,u,v,y,p,e⟩ := launch z.built.tr z.input.bound
  let t : Result := ⟨work z.built.tr.ops,y,stop z.built.tr⟩
  refine ⟨u,v,z.input.bound,?_,t,e,rfl,rfl,l,p,m,?_,fun i => z.select m i⟩
  · simp [directory,addresses]
  · exact (bound (v:=t) dim l p).trans (budget a.amount)

end Image
end FixedPoint.TM
