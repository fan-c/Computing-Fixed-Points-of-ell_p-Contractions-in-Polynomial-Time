import Machine.MTProgram

namespace FixedPoint.Binary

open Online
variable {K : ℕ} {s t : Online.State} {m : Mem} {f : Online.Frame} {ts : List Online.Frame}
    {q : Request} {x : Input}

variable {r y : List ℚ}

variable {k e n : ℕ} {S : Type} {o : Service S} {b : S} {u : Cursor}


/-- No ambiguity at the interface even with different data types in
different protocol slots. Type is fixed by the direction and port. -/
class UniqueForm (A : Type) [Form A] : Prop where
  unique : Function.Injective (form : A → Tree)

variable {A B : Type} [Form A] [Form B] [UniqueForm A] [UniqueForm B]

theorem code_injective : Function.Injective (code : A → Word) := by
  intro x y e
  exact UniqueForm.unique (Tree.unique (congrArg (· ++ ([] : Word)) e)).1

theorem show_injective : Function.Injective showTape := by
  intro x y e
  apply List.ext_getElem?
  intro n
  simpa [showTape] using congrFun e (n:ℤ)

instance : UniqueForm Bool where
  unique := by intro x y e;cases x <;> cases y <;> first | rfl | contradiction

instance : UniqueForm (A × B) where
  unique := by
    rintro ⟨a,b⟩ ⟨c,d⟩ e
    change Tree.fork (form a) (form b) = Tree.fork (form c) (form d) at e
    exact Prod.ext (UniqueForm.unique (Tree.fork.inj e).1) (UniqueForm.unique (Tree.fork.inj e).2)

instance : UniqueForm (List A) where
  unique := by
    intro x y e
    change chain x = chain y at e
    induction x generalizing y with
    | nil => cases y <;> first | rfl | contradiction
    | cons a t ih =>
      cases y with
      | nil => contradiction
      | cons b v =>
        rw [chain,chain] at e
        rw [UniqueForm.unique (Tree.fork.inj e).1,ih (Tree.fork.inj e).2]

instance : UniqueForm ℕ where
  unique := by
    intro x y e
    have h : x.bits = y.bits := UniqueForm.unique e
    rw [← unwind_bits x,h,unwind_bits]

instance : UniqueForm ℤ where
  unique := by
    intro x y e
    have h : (x.toNat,(-x).toNat) = (y.toNat,(-y).toNat) := UniqueForm.unique e
    rw [Prod.mk.injEq] at h
    omega

instance : UniqueForm ℚ where
  unique := by
    intro x y e
    have h : (x.num,x.den) = (y.num,y.den) := UniqueForm.unique e
    rw [Prod.mk.injEq] at h
    rw [← Rat.mkRat_self x,h.1,h.2,Rat.mkRat_self]

instance : UniqueForm Input where
  unique := by
    rintro ⟨d,p,e,s⟩ ⟨d',p',e',s'⟩ h
    have t : inputFields ⟨d,p,e,s⟩ = inputFields ⟨d',p',e',s'⟩ := UniqueForm.unique h
    simp only [inputFields,Prod.mk.injEq] at t
    have g := congrArg List.length t.1
    rw [List.length_replicate,List.length_replicate] at g
    rw [g,t.2.1,t.2.2.1,t.2.2.2]

theorem port_injective : Function.Injective portId := by
  intro a b h
  cases a <;> cases b <;> first | rfl | contradiction

instance : UniqueForm Request where
  unique := by
    rintro ⟨p,x⟩ ⟨q,y⟩ e
    have h : (portId p,x) = (portId q,y) := UniqueForm.unique e
    rw [Prod.mk.injEq] at h
    rw [port_injective h.1,h.2]

end FixedPoint.Binary
