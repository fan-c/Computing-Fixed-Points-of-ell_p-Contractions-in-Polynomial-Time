import Machine.NumWire

noncomputable section
namespace FixedPoint.Online.Proof.Walk
open One One.Paper Bits.Signed Tariff.Signed.Tape Cells Selection Bits Check
variable {S : Type} {p : Env S} [NeZero p.x.d] {P : One.Input (Fin p.x.d)}
  {w : Fin p.x.d → Raw} {a v : Point S} {t level : ℕ}

variable {k : ℕ} {z x : Fin p.x.d → ℝ} {row name : String}

def savedRow (a : Point S) (k n : ℕ) := (List.range n).map (fun j => cell a "2/x" k j)

theorem assembled (h : Header p P t w a) (r : Writing p P a k x p.x.d v) :
    let xs := savedRow v k p.x.d
    Site p P x v xs ∧ Database v k xs := by
  let xs := savedRow v k p.x.d
  have len : xs.length = p.x.d := by simp [xs,savedRow]
  have db : Database v k xs := by
    intro i hi
    rw [len] at hi
    simp [xs,savedRow,part,hi]
  have logical : vector p.x.d xs = x := by
    funext j
    rw [vector,← db j.val (by rw [len];exact j.isLt)]
    exact (r.points j j.isLt).1
  let B := (plan P).bits
  let l := (mapMsg B p.x.snap xs).data
  have size : l.length = p.x.d+1 := by
    unfold l mapMsg copy
    split <;> simp [len]
  have head := h.frame r.same cleanSite
  have count : ⌊val v.mem requestLen⌋₊ = l.length := by
    change ⌊num v "d"+1⌋₊ = _
    rw [head.dim,← Nat.cast_succ,Nat.floor_natCast,size]
  refine ⟨⟨len,logical,count,packet_eq (m:=v.mem) (x:=l) rfl ?_⟩,db⟩
  intro i hi
  rw [size] at hi
  cases i with
  | zero => exact r.first
  | succ i =>
    have ii : i < p.x.d := Nat.lt_of_succ_lt_succ hi
    have entry := (r.points ⟨i,ii⟩ ii).2
    change cell v "1/wire" (i+1) 0 = part ((B:ℚ)::copy B p.x.snap xs) (i+1)
    rw [entry,db i (by omega)]
    have u : i < xs.length := by omega
    cases e : p.x.snap <;> simp [tx,copy,part,List.getElem?_eq_getElem u,B]

theorem site (size : Fits (p:=p) P level) (s : Stock P w t)
    (h : Header p P t w a) (lat : (plan P).lattice z)
    (rowKey : row ∉ siteKeys) (dataKey : ("2/"++name) ∉ siteKeys)
    (index : num a row = k)
    (entries : ∀ j : Fin p.x.d, (cell a ("2/"++name) k j.val:ℝ)*(plan P).h = z j) :
    ∃ y xs, Front p (makeSite (r row) name) a y ∧
      Site p P (physical (mode w) z) y xs ∧ Database y k xs ∧
      Writing p P a k (physical (mode w) z) p.x.d y := by
  let v := a.write ⟨"1/wire",0,0,0⟩ (plan P).bits
  have init : Runs p (send 0 (r "B")) a v :=
    Runs.put rfl rfl rfl h.digits (fit_nat (p:=p) (covers size).2.2.2.1)
  have start : Writing p P a k (physical (mode w) z) 0 v :=
    ⟨(Same.refl _).write (by decide) _ _ _,fun _ _ _ => rfl,rfl,fun _ u => by omega⟩
  have count : ⌊val v.mem (r "d")⌋₊ = p.x.d := by
    change ⌊num a "d"⌋₊ = _
    rw [h.dim,Nat.floor_natCast]
  obtain ⟨y,run,fr⟩ := iterate (R:=Writing p P a k (physical (mode w) z))
    (s:="j") (c:=sampleCode row name) count (Nat.le_of_succ_le size.dims.1) start
    (fun i hi _ f => atSite (j:=⟨i,hi⟩) size s h lat rowKey dataKey index entries f)
  have done := assembled h fr
  exact ⟨y,_,.cons init (.cons run .nil),done.1,done.2,fr⟩

end FixedPoint.Online.Proof.Walk
