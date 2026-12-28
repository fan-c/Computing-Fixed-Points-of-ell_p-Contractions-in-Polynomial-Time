import Machine.MTTree

namespace FixedPoint.Binary


theorem scanOne (d : Dest) (x : Tree) (m y b c t : Word) {s : Store} {k : ℕ}
    (f : Go (scanning d) (scatter d (x.bits.reverse++y) m b c t) s k) :
    Go (scanning d) (scatter d y (x.bits++m) b c (false::t)) s (3*x.size+k) := by
  induction x generalizing y m t k with
  | tip =>
    change Go _ (scatter d y (false::m) b c (false::t)) _ (1+2+k)
    refine Exec.tick (l:=[]) (r:=[]) (n:=2) rfl .act ?_
    rw [scatter_cons]
    exact f
  | fork x z a b₀ =>
    rw [Tree.fork_size,Tree.bits,List.cons_append,List.append_assoc]
    rw [show 3*(x.size+z.size+1)+k=1+2+(3*x.size+(3*z.size+k)) by omega]
    refine Exec.tick (l:=[]) (r:=[]) (n:=2) rfl .act ?_
    rw [scatter_cons]
    apply a
    apply b₀
    simpa only [Tree.bits,List.reverse_cons,List.reverse_append,List.append_assoc,
      List.singleton_append] using f

theorem scanAll (d : Dest) (x : Tree) (m b c : Word) :
    Go (scan d) ⟨x.bits++m,b,c,[]⟩ (scatter d x.bits.reverse m b c []) (3*x.size+3) := by
  have f : Go (scanning d) (scatter d (x.bits.reverse++[]) m b c [])
      (scatter d x.bits.reverse m b c []) 1 := by
    rw [List.append_nil];exact .done rfl
  have g := scanOne d x m [] b c [] f
  have h : Go (.act fun _ => ⟨.keep,.keep,.keep,.put false⟩) ⟨x.bits++m,b,c,[]⟩
      (scatter d [] (x.bits++m) b c [false]) 2 := by cases d <;> exact .act
  exact (h.thenRun g).up (by omega)

def shiftB := Cmd.loop (fun h => h.b.isSome)
  (.act fun h => ⟨.put (h.b.getD false),.take,.keep,.keep⟩)

def shiftC (copy : Bool) := Cmd.loop (fun h => h.c.isSome)
  (.act fun h => ⟨.put (h.c.getD false),if copy then .put (h.c.getD false) else .keep,.take,.keep⟩)

theorem fromB (x m c : Word) :
    Go shiftB ⟨m,x,c,[]⟩ ⟨x.reverse++m,[],c,[]⟩ (3*x.length+1) := by
  induction x generalizing m with
  | nil => exact .done rfl
  | cons h t ih =>
    rw [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append,
      show 3*(t.length+1)+1 = 1+2+(3*t.length+1) by omega]
    exact Exec.tick (l:=[]) (r:=[]) (n:=2) rfl .act (ih (h::m))

theorem fromC (x m b : Word) (copy : Bool) :
    Go (shiftC copy) ⟨m,b,x,[]⟩
      ⟨x.reverse++m,if copy then x.reverse++b else b,[],[]⟩ (3*x.length+1) := by
  induction x generalizing m b with
  | nil => simp only [List.reverse_nil,List.nil_append,ite_self];exact .done rfl
  | cons h t ih =>
    rw [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append,
      show 3*(t.length+1)+1 = 1+2+(3*t.length+1) by omega]
    cases copy
    · exact Exec.tick (l:=[]) (r:=[]) (n:=2) rfl .act (ih (h::m) b)
    rw [if_pos rfl,List.append_assoc,List.singleton_append]
    exact Exec.tick (l:=[]) (r:=[]) (n:=2) rfl .act (ih (h::m) (h::b))

end FixedPoint.Binary
