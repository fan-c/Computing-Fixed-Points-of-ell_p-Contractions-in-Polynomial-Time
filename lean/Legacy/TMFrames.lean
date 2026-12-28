import Legacy.TMController

/-! Concrete row-major request lists and packed rational answers. -/
noncomputable section
namespace FixedPoint.TM
open Bits Tariff
variable {w n m : ℕ} {s h t : Tape} {I : Type} {x : ℝ} {b : Size} {D : Band b}

structure Args (w : ℕ) (h : Tape) (n : ℕ) where
  offsets : List ℕ
  request : Tape
  reads : gather w h offsets = some request
  len : request.length = n*span w

namespace Args

theorem append (u : List ℕ) (e : gather w h u = some s) (v : List ℕ)
    (z : gather w h v = some t) : gather w h (u++v) = some (s++t) := by
  induction u generalizing s with
  | nil => simp [gather] at e;subst s;simpa using z
  | cons i is ih =>
    cases a : read w i h with
    | none => simp [gather,a] at e
    | some q =>
      cases f : gather w h is with
      | none => simp [gather,a,f] at e
      | some r =>
        simp [gather,a,f] at e;subst s
        simp [gather,a,ih f]

def add (a : Args w h n) (c : Args w h m) : Args w h (n+m) :=
  ⟨a.offsets++c.offsets,a.request++c.request,append _ a.reads _ c.reads,
    by rw [List.length_append,a.len,c.len,add_mul]⟩

def single (r : Ref w h x) : Args w h 1 := by
  let q := r.valid.1.choose
  have e : read w r.offset h = some q := r.valid.1.choose_spec.1
  exact ⟨[r.offset],pack w q,by simp [gather,e],by simp⟩

def walk {f : I → ℝ} (a : ∀ i, Ref w h (f i)) (l : List I) : Args w h l.length := by
  induction l with
  | nil => exact ⟨[],[],rfl,by simp⟩
  | cons i is ih =>
    rw [List.length_cons,add_comm]
    exact (single (a i)).add ih

def all [Fintype I] {f : I → ℝ} (a : ∀ i, Ref w h (f i)) :
    Args w h (Fintype.card I) := by
  simpa using walk a (Build.order I)

def matrix {J : Type} [Fintype I] [Fintype J] {f : I → J → ℝ}
    (a : ∀ i j, Ref w h (f i j)) : Args w h (Fintype.card I*Fintype.card J) := by
  simpa [List.length_product] using walk (f:=fun p : I × J => f p.1 p.2)
    (fun p => a p.1 p.2) (Build.order I ×ˢ Build.order J)

end Args

structure Vector (w : ℕ) (n : ℕ) (f : I → ℝ) where
  data : Tape
  len : data.length = n*span w
  atKey : ∀ i, Ref w data (f i)

namespace Vector

def singleton (e : Short w x) : Vector w 1 (fun _ : Unit => x) := by
  let q := (encode e).choose
  have a : (q:ℝ) = x := (encode e).choose_spec.1
  have u : widthOK w q := fitsWord (a.symm ▸ e)
  exact ⟨pack w q,by simp,fun _ => Ref.here q a u⟩

def pair {J : Type} {f : I → ℝ} {g : J → ℝ} (v : Vector w n f) (z : Vector w m g) :
    Vector w (n+m) (Sum.elim f g) := by
  refine ⟨v.data++z.data,by rw [List.length_append,v.len,z.len,add_mul],?_⟩
  rintro (i|j)
  · exact Ref.keep z.data (v.atKey i)
  · exact Ref.shift v.data (z.atKey j)

def ordered {f : I → ℝ} (a : ∀ i, Short w (f i)) (l : List I) :
    Vector w l.length (fun i : {x // x ∈ l} => f i) := by
  induction l with
  | nil => exact ⟨[],by simp,fun x => False.elim (by simpa using x.property)⟩
  | cons i is ih =>
    let c := (singleton (a i)).pair ih
    refine ⟨c.data,by rw [c.len,List.length_cons,add_comm 1],?_⟩
    rintro ⟨x,hx⟩
    by_cases e : x = i
    · subst x;exact c.atKey (.inl ())
    · exact c.atKey (.inr ⟨x,(List.mem_cons.mp hx).resolve_left e⟩)

def of [Fintype I] {f : I → ℝ} (a : ∀ i, Short w (f i)) : Vector w (Fintype.card I) f := by
  let u := ordered a (Build.order I)
  exact ⟨u.data,by rw [u.len,Build.order_len],fun i => u.atKey ⟨i,Build.covers i⟩⟩

def matrix {J : Type} [Fintype I] [Fintype J] {f : I → J → ℝ}
    (a : ∀ i j, Short w (f i j)) :
    Vector w (Fintype.card I*Fintype.card J) (fun p : I × J => f p.1 p.2) := by
  let u := ordered (f:=fun p : I × J => f p.1 p.2)
    (fun p => a p.1 p.2) (Build.order I ×ˢ Build.order J)
  exact ⟨u.data,by simp [u.len,List.length_product],fun p =>
    u.atKey ⟨p,List.mem_product.mpr ⟨Build.covers p.1,Build.covers p.2⟩⟩⟩

end Vector

/-- An actual exchange. A zero query batch has no tape effect and
consumes no message. All other calls verify the supplied input bytes. -/
def exchange {p : ℕ} {f : I → ℝ} (tag : Fin 8) (a : Args (D.W 32) h n)
    (v : Vector (D.W 32) m f) (ar : n ≤ 3*((b.H+1)*p)) (ret : m ≤ (b.H+1)*p) :
    Trace D h p := by
  refine ⟨if p = 0 then [] else [.receive tag a.offsets v.data.length],
    if p = 0 then [] else [⟨tag,a.request,v.data⟩], h++v.data,⟨_,rfl⟩,?_,?_,?_,?_,?_⟩
  · intro z
    by_cases e : p = 0
    · have u : v.data = [] := by
        apply List.eq_nil_of_length_eq_zero
        rw [v.len,show m = 0 by simp [e] at ret;omega,zero_mul]
      simp [e,u,run]
    · simp [e,run,step,a.reads]
  · split <;> simp [cost];omega
  · rw [List.length_append,v.len];gcongr
  · split
    · simp [traffic]
    · simp only [traffic,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,a.len,v.len]
      have u := Nat.mul_le_mul_right (span (D.W 32)) ar
      rw [mul_assoc] at u
      have := Nat.mul_le_mul_right (span (D.W 32)) ret
      omega
  · split <;> simp;omega

def returned {p : ℕ} {f : I → ℝ} {j : ℕ} (tag : Fin 8) (a : Args (D.W 32) h n)
    (v : Vector (D.W 32) m f) (ar : n ≤ 3*((b.H+1)*p)) (ret : m ≤ (b.H+1)*p)
    (size : ∀ i, Short (D.W j) (f i)) :
    Build D h p j (fun T => ∀ i, f i ∈ₚ T) :=
  ⟨exchange tag a v ar ret,fun _ y i => y ⟨Ref.shift h (v.atKey i),⟨size i⟩⟩⟩

end FixedPoint.TM
