import Machine.MTForm

namespace FixedPoint.Binary

variable {I J A B : Type} [Form A] [Form B] {u : I → Tree} {f g : I → A} {p : I → Bool}


def dropTrue := pop ;;ₜ pop ;;ₜ pop

theorem stripTrue (z : Word) :
    Go dropTrue (fresh ((form true).bits++z)) (fresh z) 6 := by
  exact Go.thenRun (Go.popBit true _) (Go.thenRun (Go.popBit false _) (Go.popBit false z))

theorem stripFalse (z : Word) :
    Go pop (fresh ((form false).bits++z)) (fresh z) 2 := Go.popBit false z

def inspectBit := Cmd.branch test
  (scan .none ;;ₜ literal (form true).bits) (scan .none ;;ₜ literal (form false).bits)

def Tree.tag : Tree → Bool
  | .tip => false
  | .fork _ _ => true

theorem tagOne (x : Tree) (z : Word) :
    Go inspectBit (fresh (x.bits++z)) (fresh ((form x.tag).bits++z)) (3*x.size+12) := by
  have f (v : Bool) := Go.thenRun (scanAll .none x z [] []) (Go.literal (form v).bits z)
  cases x with
  | tip => exact (Exec.no (p:=test) rfl (f false)).up (by decide)
  | fork a b =>
    have r := Exec.yes (p:=test) (y:=scan .none ;;ₜ literal (form false).bits)
      (show test (heads (fresh ((a.fork b).bits++z))) = true from rfl) (f true)
    exact r.up (by rw [show (form true).bits.length = 3 from rfl];omega)

theorem Has.tag (h : Has u f) : Has u (fun i => (form (f i)).tag) :=
  h.code.trans ⟨inspectBit,_,((Low.const _ 3).mul (.ident _)).add (.const _ 12),
    fun i => tagOne (form (f i))⟩

theorem Has.branch (h : Has u p)
    (yes : Has (fun i : {i // p i = true} => u i) (fun i => f i))
    (no : Has (fun i : {i // p i = false} => u i) (fun i => f i)) : Has u f := by
  obtain ⟨c,n,h,k⟩ := h.code
  obtain ⟨a,e,l⟩ := yes.code.limit
  obtain ⟨b,d,q⟩ := no.code.limit
  have t := (Low.ident (width u)).add (.const _ 2)
  refine ⟨duplicate ;;ₜ c ;;ₜ Cmd.branch test (dropTrue ;;ₜ a) (pop ;;ₜ b),_,
    (((Low.const _ 12).mul (.ident _)).add (.const _ 6)).add
      (h.add (((Low.const _ 7).add (t.pow e)).add (t.pow d))),fun i z => ?_⟩
  apply Go.thenRun (copyTop (u i) z)
  apply Go.thenRun (k i _)
  dsimp only
  cases h₀ : p i with
  | true =>
    have j : Go a (fresh ((u i).bits++z)) (fresh ((form (f i)).bits++z)) ((width u i+2)^e) :=
      l ⟨i,h₀⟩ z
    apply Exec.up (Exec.yes (p:=test) rfl ((stripTrue _).thenRun j))
    omega
  | false =>
    have j : Go b (fresh ((u i).bits++z)) (fresh ((form (f i)).bits++z)) ((width u i+2)^d) :=
      q ⟨i,h₀⟩ z
    apply Exec.up (Exec.no (p:=test) rfl ((stripFalse _).thenRun j))
    omega

theorem Has.ite (h : Has u p) (a : Has u f) (b : Has u g) :
    Has u (fun i => if p i then f i else g i) :=
  h.branch ((a.reindex Subtype.val).congr fun i => (if_pos i.property).symm)
    ((b.reindex Subtype.val).congr fun i => (if_neg (by simp [i.property])).symm)

theorem Has.not (h : Has u p) : Has u (fun i => !p i) :=
  (h.ite (.const _ false) (.const _ true)).congr fun i => by cases p i <;> rfl

theorem Has.and {q : I → Bool} (h : Has u p) (k : Has u q) :
    Has u (fun i => p i && q i) :=
  (h.ite k (.const _ false)).congr fun i => by cases p i <;> rfl

end FixedPoint.Binary
