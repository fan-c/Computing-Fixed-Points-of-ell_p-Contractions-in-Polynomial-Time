import Legacy.TMScan
import Legacy.TMIndices
import Machine.TMProgress

namespace FixedPoint.TM

def offsets : Op → List ℕ
  | .load i => [i]
  | .receive _ ids _ => ids
  | _ => []

def controls (w : ℕ) (o : Op) : Tape := (offsets o).flatMap (pattern w)

theorem control_count (w : ℕ) (o : Op) : (controls w o).length = readCost w o := by
  cases o with
  | receive t ids len =>
    induction ids with
    | nil => rfl
    | cons i is ih =>
      simp only [controls,offsets,List.flatMap_cons,List.length_append,readCost,List.map_cons,
        List.sum_cons] at ih ⊢
      rw [ih]
      simp [pattern]
  | _ => simp [controls,offsets,pattern,readCost]

theorem uses {w : ℕ} {o : Op} {s t : State} (e : step w o s = some t) :
    ∀ i ∈ offsets o, ∃ q, read w i s.heap = some q := by
  rcases s with ⟨h,x,b⟩
  cases o with
  | load i =>
    cases a : read w i h with
    | none => simp [step,a] at e
    | some q => simp [offsets,a]
  | receive tag ids len =>
    have aux {l : List ℕ} {u : Tape} (g : gather w h l = some u) :
        ∀ i ∈ l, ∃ q, read w i h = some q := by
      induction l generalizing u with
      | nil => simp
      | cons i is ih =>
        cases f : read w i h with
        | none => simp [gather,f] at g
        | some y =>
          cases z : gather w h is with
          | none => simp [gather,f,z] at g
          | some v =>
            intro j m
            exact (List.mem_cons.mp m).elim (fun r => r.symm ▸ ⟨y,f⟩) (ih z j)
    cases b with
    | nil => contradiction
    | cons p b =>
      cases g : gather w h ids with
      | none => simp [step,g] at e
      | some a => exact aux g
  | _ => simp [offsets]

theorem routed_step {w : ℕ} {o : Op} {s t : State} (e : step w o s = some t) :
    (controls w o).length = readCost w o ∧
    ∀ i ∈ offsets o, ∃ q l r, read w i s.heap = some q ∧
      route (i+span w) ⟨pattern w i,s.heap,[]⟩ = some ⟨[],r,l.reverse⟩ ∧
      parse w l = some (q,[]) := by
  refine ⟨control_count _ _,fun i h => ?_⟩
  obtain ⟨q,a⟩ := uses e i h
  obtain ⟨l,r,y,z⟩ := routed a
  exact ⟨q,l,r,a,y,z⟩

end FixedPoint.TM
