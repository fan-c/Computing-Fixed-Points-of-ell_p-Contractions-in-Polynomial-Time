import Machine.MTGrowth

namespace FixedPoint.Binary

variable {I J : Type} {u v w : I → Tree}


def width (u : I → Tree) := fun i => (u i).size

/-- One finite program, valid for the whole indexed family, with arbitrary
unread suffix on tape A. No auxiliary information about the index is given. -/
def Computes (u v : I → Tree) : Prop :=
  ∃ (c : Cmd) (n : I → ℕ), Low (width u) n ∧
    ∀ i z, Go c (fresh ((u i).bits++z)) (fresh ((v i).bits++z)) (n i)

theorem Computes.limit (h : Computes u v) :
    ∃ (c : Cmd) (e : ℕ), ∀ i z,
      Go c (fresh ((u i).bits++z)) (fresh ((v i).bits++z)) ((width u i + 2)^e) := by
  obtain ⟨c,n,⟨e,h⟩,k⟩ := h
  exact ⟨c,e,fun i z => (k i z).up (h i)⟩

theorem Computes.small (h : Computes u v) : Low (width u) (width v) := by
  obtain ⟨c,n,h,k⟩ := h
  refine ((Low.ident _).add h).mono fun i => ?_
  simpa only [fresh,List.append_nil] using (k i []).lengthA

theorem Computes.ident (u : I → Tree) : Computes u u :=
  ⟨nop,_,.const _ 2,fun _ _ => Go.idle _⟩

theorem Computes.reindex (h : Computes u v) (j : J → I) :
    Computes (fun i => u (j i)) (fun i => v (j i)) := by
  obtain ⟨c,n,h,k⟩ := h
  exact ⟨c,_,h.reindex j,fun i => k (j i)⟩

theorem Computes.trans (h : Computes u v) (l : Computes v w) : Computes u w := by
  have t := h.small
  obtain ⟨c,n,h,k⟩ := h
  obtain ⟨d,m,l,q⟩ := l
  exact ⟨c ;;ₜ d,_,h.add (t.trans l),fun i z => (k i z).thenRun (q i z)⟩

theorem Computes.const (u : I → Tree) (x : Tree) : Computes u (fun _ => x) :=
  ⟨scan .none ;;ₜ literal x.bits,_,
    (((Low.const _ 3).mul (.ident _)).add (.const _ 3)).add (.const _ (2*x.size+2)),
    fun i z => Go.thenRun (scanAll .none (u i) z [] []) (Go.literal x.bits z)⟩

theorem Computes.left (h : Computes u (fun i => (v i).fork (w i))) : Computes u v :=
  h.trans ⟨firstPart,_,((Low.const _ 6).mul (.ident _)).add (.const _ 3),
    fun i => getFirst (v i) (w i)⟩

theorem Computes.right (h : Computes u (fun i => (v i).fork (w i))) : Computes u w :=
  h.trans ⟨secondPart,_,((Low.const _ 3).mul (.ident _)).add (.const _ 2),
    fun i => getSecond (v i) (w i)⟩

theorem Computes.pair (h : Computes u v) (l : Computes u w) :
    Computes u (fun i => (v i).fork (w i)) := by
  have a := h.small
  have b := l.small
  obtain ⟨c,n,h,k⟩ := h
  obtain ⟨d,m,l,q⟩ := l
  have swap {x y : I → ℕ} (x₀ : Low (width u) x) (y₀ : Low (width u) y) :=
    ((Low.const _ 6).mul (x₀.add y₀)).add (.const _ 8)
  refine ⟨duplicate ;;ₜ c ;;ₜ exchangeTop ;;ₜ d ;;ₜ exchangeTop ;;ₜ push true,_,
    (((Low.const _ 12).mul (.ident _)).add (.const _ 6)).add
      (h.add ((swap a (.ident _)).add (l.add ((swap b a).add (.const _ 2))))),fun i z => ?_⟩
  rw [Tree.bits,List.cons_append,List.append_assoc]
  exact (copyTop (u i) z).thenRun ((k i _).thenRun ((swapTop (v i) (u i) z).thenRun
    ((q i _).thenRun ((swapTop (w i) (v i) z).thenRun (Go.pushBit _ true)))))

end FixedPoint.Binary
