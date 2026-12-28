import Machine.MTAddresses

namespace FixedPoint.Binary

open Online
variable {K : ℕ} {s t : Online.State} {m : Mem} {f : Online.Frame} {ts : List Online.Frame}
    {q : Request} {x : Input}


structure Room (K : ℕ) (s : Online.State) : Prop where
  sound : Stable K K s
  listed : Listed s
  keys : Keys K s
  dueLe : due K s.todo ≤ price K solver
  count : s.mem.heap.length + due K s.todo ≤ 5 + price K solver

theorem Room.keysStep (h : Room K s) : after (Keys K) (step K K s) := by
  rcases s with ⟨_|⟨f,fs⟩,m⟩
  · trivial
  have a : label f ∈ table := h.listed _ List.mem_cons_self
  have l : ∀ r ∈ m.heap, mass r.1 ≤ keyRoom K := h.keys
  have cons {z : ℚ} {x : Key} (hx : mass x ≤ keyRoom K) :
      ∀ r ∈ (x,z)::m.heap, mass r.1 ≤ keyRoom K :=
    List.forall_mem_cons.mpr ⟨hx,l⟩
  cases f with
  | exec c =>
    cases c with
    | put name i j k e =>
      simp only [step,dispatch]
      split
      · have p := h.dueLe
        simp only [due_cons,Online.weight,price] at p
        have ht : Within m (base K K) := h.sound.narrow
        have n : name ∈ names := named a
        exact cons (mass_key n (index_room ht _ (by omega))
          (index_room ht _ (by omega)) (index_room ht _ (by omega)))
      trivial
    | _ =>
      simp only [step,dispatch]; (try split) <;> first | exact l | trivial
  | iter _ _ n =>
    cases n with
    | zero => exact l
    | succ n =>
      simp only [step,dispatch]
      split
      · exact cons (scalar_key (named a))
      exact l

theorem room_start (x : Input) (k : ℕ) : Room (ceiling x k) (start (ceiling x k) solver x) := by
  obtain ⟨d,p,e⟩ := sized x k
  refine ⟨boot_ok _ _ d p e,?_,keys_boot _ _,?_,?_⟩
  · intro f hf
    obtain rfl := List.mem_singleton.mp hf
    exact root_in _
  all_goals exact le_rfl

theorem Room.next (h : Room K s) (e : step K K s = .next t) :
    Room K t ∧ due K t.todo < due K s.todo := by
  have l := listed_step (K:=K) h.listed
  have u := h.keysStep
  have b := preserve h.sound
  have p := spend K K s
  rw [e] at l u b p
  rw [left] at p
  have := active e
  have := heap_growth e
  have := h.count
  have := h.dueLe
  exact ⟨⟨b,l,u,by omega,by omega⟩,by omega⟩

theorem Room.ask (h : Room K s) (e : step K K s = .ask q t)
    {r : List ℚ} {w : Online.State} (a : respond K K t r = some w) :
    Room K w ∧ due K w.todo < due K s.todo := by
  have l := listed_step (K:=K) h.listed
  have u := h.keysStep
  have b := preserve h.sound
  have p := spend K K s
  rw [e] at l u b p
  rw [left] at p
  have g := supplied (s:=t) b a
  obtain ⟨v,y,_⟩ := askHeap e
  have := h.count
  have := h.dueLe
  unfold respond at a
  split at a
  · cases a
    exact ⟨⟨g,l,u,show due K t.todo ≤ _ by omega,
      show t.mem.heap.length + due K t.todo ≤ _ by omega⟩,show due K t.todo < _ by omega⟩
  contradiction

end FixedPoint.Binary
