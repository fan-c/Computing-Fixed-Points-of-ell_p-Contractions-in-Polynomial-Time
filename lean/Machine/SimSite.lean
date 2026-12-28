import Machine.SimBoot

namespace FixedPoint.Online.Proof.Walk
open Check Cells One.Paper Dialog
variable {S : Type} {p : Env S} [NeZero p.x.d] {P : One.Input (Fin p.x.d)}
  {a b : Point S} {level : ℕ}

def makeSite (row : E) (name : String) : List C := [
  send 0 (r "B"),
  times "j" (r "d") (block [
    set "logical" (clip ((r "h")*at₂ name row (r "j"))),
    invert (r "j") (r "logical") (ceilE (2*total (r "j"))/2),
    put₂ "x" row (r "j") (r "inv"),sendPoint ((r "j")+1) (r "inv")])]

def requestLen := r "d"+1

structure Site (p : Env S) [NeZero p.x.d] (P : One.Input (Fin p.x.d))
    (z : Fin p.x.d → ℝ) (v : Point S) (xs : List ℚ) : Prop where
  len : xs.length = p.x.d
  logical : vector p.x.d xs = z
  message : Wire v requestLen (mapMsg (plan P).bits p.x.snap xs).data

/-- The actual signed map call. Only the arithmetic preparation
precedes this boundary. The oracle length and dyadic word checks
follow from its contract on the cube. -/
theorem query {row : E} {name : String} {z : Fin p.x.d → ℝ} {xs : List ℚ}
    (size : Fits (p:=p) P level) (maps : MapLaw P.F p.o)
    (ready : Front p (makeSite row name) a b) (site : Site p P z b xs) (cube : InCube z) :
    ∃ v, Runs p (Signed.physical row name) a v ∧ v.mem.heap = b.mem.heap ∧
      vector p.x.d v.mem.reply = (device P p.x.snap).O z ∧
      v.past = (mapMsg (plan P).bits p.x.snap xs,v.mem.reply)::b.past ∧
      matchesAt (plan P).bits p.x.d p.x.snap xs (mapMsg (plan P).bits p.x.snap xs,v.mem.reply) := by
  have msg := site.message
  have len : (mapMsg (plan P).bits p.x.snap xs).data.length = p.x.d+1 := by
    cases hv : p.x.snap <;> simp [mapMsg,copy,site.len]
  obtain ⟨run,_,check,val,_⟩ := map_step maps P.cube site.len
    (site.logical.symm ▸ cube) (covers size).1 (covers size).2.2.2.1
    (msg.count.trans len) (by rw [← len];exact msg.wire)
  exact ⟨_,(ready.append (.cons run .nil)).blockRun,rfl,by rw [← site.logical];exact val,rfl,check⟩


omit [NeZero p.x.d] in
theorem ifYes {e : E} {c : C} (t : val a.mem e = 1) (r : Runs p c a b) :
    Runs p (onlyIf e c) a b := fun _ =>
  .internal (by simp [Point.cursor,step,dispatch,onlyIf,t]) rfl rfl (r _)

omit [NeZero p.x.d] in
theorem ifNo {e : E} {c : C} (t : val a.mem e ≠ 1) :
    Runs p (onlyIf e c) a a := fun _ =>
  .internal (by simp [Point.cursor,step,dispatch,onlyIf,t]) rfl rfl (Runs.skip _)

end FixedPoint.Online.Proof.Walk
