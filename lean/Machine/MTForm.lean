import Machine.MTCompute

namespace FixedPoint.Binary


class Form (A : Type) where
  form : A → Tree
export Form (form)

instance : Form Tree := ⟨id⟩
instance : Form Bool := ⟨fun b => if b then .fork .tip .tip else .tip⟩
instance {A B : Type} [Form A] [Form B] : Form (A × B) :=
  ⟨fun p => .fork (form p.1) (form p.2)⟩

def chain {A : Type} [Form A] : List A → Tree
  | [] => .tip
  | x :: t => .fork (form x) (chain t)

instance {A : Type} [Form A] : Form (List A) := ⟨chain⟩

def mass {A : Type} [Form A] (a : A) := (form a).size

variable {I J A B : Type} [Form A] [Form B] {u : I → Tree} {f g : I → A} {p : I → Bool}

@[simp] theorem mass_pair (x : A) (y : B) : mass (x,y) = mass x + mass y + 1 :=
  Tree.fork_size _ _
@[simp] theorem mass_nil : mass ([] : List A) = 1 := rfl
@[simp] theorem mass_cons (x : A) (y : List A) : mass (x::y) = mass x + mass y + 1 :=
  Tree.fork_size _ _
theorem mass_bool (x : Bool) : mass x ≤ 3 := by cases x <;> decide

theorem mass_list (b : ℕ) (x : List A) (h : ∀ a ∈ x, mass a ≤ b) :
    mass x ≤ (b+1)*x.length+1 := by
  induction x with
  | nil => simp
  | cons a x ih =>
    have l := h a (.head _)
    have r := ih fun y hy => h y (.tail _ hy)
    rw [mass_cons,List.length_cons,Nat.mul_succ]
    omega

theorem length_mass (x : List A) : x.length ≤ mass x := by
  induction x with
  | nil => simp
  | cons a x ih => rw [mass_cons,List.length_cons];omega

/-- Typed family of pure computations. -/
def Has (u : I → Tree) (f : I → A) := Computes u (fun i => form (f i))

theorem Has.code (h : Has u f) : Computes u (fun i => form (f i)) := h
theorem Has.small (h : Has u f) : Low (width u) (fun i => mass (f i)) := h.code.small
theorem Has.ident (f : I → A) : Has (fun i => form (f i)) f := Computes.ident _
theorem Has.const (u : I → Tree) (a : A) : Has u (fun _ => a) := Computes.const _ _
theorem Has.reindex (h : Has u f) (j : J → I) :
    Has (fun i => u (j i)) (fun i => f (j i)) := h.code.reindex j
theorem Has.congr (h : Has u f) (l : ∀ i, f i = g i) : Has u g := funext l ▸ h
theorem Has.cast {b : I → B} (h : Has u f) (l : ∀ i, form (f i) = form (b i)) :
    Has u b := by unfold Has at *;rwa [← funext l]
theorem Has.to {b : I → B} (h : Has u f) (l : Has (fun i => form (f i)) b) :
    Has u b := h.code.trans l
theorem Has.map (h : Has u f) {a : A → B} (l : Has form a) :
    Has u (fun i => a (f i)) := h.to (l.reindex f)
theorem Has.pair {b : I → B} (h : Has u f) (l : Has u b) :
    Has u (fun i => (f i,b i)) := h.code.pair l
theorem Has.fst {b : I → A × B} (h : Has u b) : Has u (fun i => (b i).1) :=
  Computes.left (w:=fun i => form (b i).2) h
theorem Has.snd {b : I → A × B} (h : Has u b) : Has u (fun i => (b i).2) :=
  Computes.right (v:=fun i => form (b i).1) h
theorem Has.cons {t : I → List A} (h : Has u f) (l : Has u t) :
    Has u (fun i => f i :: t i) := h.code.pair l

end FixedPoint.Binary
