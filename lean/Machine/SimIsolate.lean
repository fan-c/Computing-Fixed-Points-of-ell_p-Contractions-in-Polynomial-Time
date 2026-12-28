import Machine.SimAxes

/-! Isolate register arithmetic from the interactive protocol. The test
environment below is used only for statements about individual numerical
fragments. It permits no exchange. Every such derivation lifts to every
actual service and leaves the service state and transcript untouched. -/
namespace FixedPoint.Online.Proof.Isolate
variable {S : Type} {x : Input} {k : ℕ} {K W : ℕ} {o : Service S}

abbrev closed (K W : ℕ) (x : Input) : Env Unit :=
  ⟨K,W,x,fun _ _ => (List.replicate (K+1) 0,())⟩

abbrev lab (k : ℕ) (x : Input) := closed (ceiling x k) (ceiling x k) x

def erase (a : Point S) : Point Unit := ⟨a.mem,a.past,()⟩
def fill (v : Point Unit) (b : S) : Point S := ⟨v.mem,v.past,b⟩

/-- The list of frames is unchanged by the change of environment.
The external constructor is impossible, including at the last step. -/
theorem pure {t l : List Frame} {u v : Point Unit}
    (h : Path (closed K W x) t u l v) (b : S) :
    Path (⟨K,W,x,o⟩ : Env S) t (fill u b) l (fill v b) ∧ v.past = u.past := by
  induction h with
  | refl => exact ⟨.refl,rfl⟩
  | @internal f t l a y z go same _ _ ih =>
    exact ⟨.internal (b:=fill y b) (t:=t) go same rfl ih.1,ih.2.trans same⟩
  | external _ len => simp at len

variable {p : Env S} {a : Point S} {v : Point Unit} {c : C} {l : List C}
abbrev localEnv (p : Env S) := closed p.K p.W p.x

theorem run (p : Env S) (a : Point S) (h : Runs (localEnv p) c (erase a) v) :
    Runs p c a (fill v a.backend) := fun t => (pure (o:=p.o) (h t) a.backend).1

theorem front (p : Env S) (a : Point S) (h : Front (localEnv p) l (erase a) v) :
    Front p l a (fill v a.backend) := fun ys t => (pure (o:=p.o) (h ys t) a.backend).1

theorem history (h : Front (closed K W x) l (erase a) v) :
    v.past = a.past :=
  (pure (o:=fun (_ : Unit) _ => ([],())) (h [] []) ()).2

theorem data {e : E} {l : List ℚ} {v : Point Unit} (b : S) (h : Dialog.Wire v e l) :
    Dialog.Wire (fill v b) e l := ⟨h.count,h.wire⟩

end FixedPoint.Online.Proof.Isolate
