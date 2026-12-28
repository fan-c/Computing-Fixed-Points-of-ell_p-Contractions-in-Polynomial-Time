import Machine.OnlineStable

/-! Dispatch using online generation and the checked replay arithmetic.
The controller never puts a request on the replay bus. -/
namespace FixedPoint.Online
variable {K W w A : ℕ} {s : State} {m : Mem}

def scalarAt (w : ℕ) (m : Mem) (e : E) : ℚ :=
  match TM.run w (emit m w e) ⟨image w m,[],[]⟩ with
  | some ⟨_,v::_,_⟩ => v
  | _ => 0

theorem calc_ok (h : Within m (base K W)) {e : E} (u : nodes e ≤ A) :
    scalarAt ((base K W+1)*A) m e = val m e := by
  rw [scalarAt,simulate h e (Nat.mul_le_mul_left _ u)]

def generated (K W w : ℕ) (m : Mem) (tail : List Frame) : Frame → Event
  | .exec .skip => .next ⟨tail,m⟩
  | .exec (.seq a b) => .next ⟨.exec a :: .exec b :: tail,m⟩
  | .exec (.cond t a b) =>
    .next ⟨.exec (if scalarAt w m t = 1 then a else b) :: tail,m⟩
  | .exec (.put a i j k e) =>
    let x := scalarAt w m e
    if bitsOK W x then .next ⟨tail,push m ⟨a,⌊scalarAt w m i⌋₊,⌊scalarAt w m j⌋₊,⌊scalarAt w m k⌋₊⟩ x⟩ else .error
  | .exec (.guard e) => if scalarAt w m e = 1 then .next ⟨tail,m⟩ else .error
  | .exec (.loop a e g b) =>
    let n := ⌊scalarAt w m e⌋₊
    if n ≤ K then .next ⟨.iter a 0 n g b :: tail,m⟩ else .error
  | .iter _ _ 0 _ _ => .next ⟨tail,m⟩
  | .iter a i (n+1) g b =>
    let u := push m ⟨a,0,0,0⟩ i
    if scalarAt w u g = 1 then .next ⟨.exec b :: .iter a (i+1) n g b :: tail,u⟩ else .next ⟨tail,m⟩
  | .exec (.call p e) =>
    let n := ⌊scalarAt w m e⌋₊
    if n ≤ K then .ask ⟨p,data m n⟩ ⟨tail,⟨m.heap,[]⟩⟩ else .error
  | .exec (.finish e) =>
    let n := ⌊scalarAt w m e⌋₊
    if n ≤ K then .result (data m n) else .error

def machineStep (K W w : ℕ) (s : State) : Event :=
  match s.todo with
  | [] => .error
  | f::fs => generated K W w s.mem fs f

def operands : Frame → List E
  | .exec (.put _ i j k v) => [i,j,k,v]
  | .exec (.cond t _ _) | .exec (.loop _ t _ _) | .exec (.guard t)
  | .exec (.call _ t) | .exec (.finish t) | .iter _ _ (_+1) t _ => [t]
  | _ => []

def env (m : Mem) : Frame → Mem
  | .iter a i (_+1) _ _ => push m ⟨a,0,0,0⟩ i
  | _ => m

def emitted (w : ℕ) (m : Mem) (f : Frame) :=
  (operands f).flatMap (emit (env m f) w)

theorem emitted_bound (K w : ℕ) (m : Mem) (f : Frame) :
    TM.work (emitted w m f) ≤ bill K f := by
  have u (l : List E) : TM.work (l.flatMap (emit (env m f) w)) ≤ (l.map nodes).sum := by
    induction l with
    | nil => exact le_rfl
    | cons a l ih =>
      rw [List.flatMap_cons,TM.work_app,List.map_cons,List.sum_cons]
      exact Nat.add_le_add (emit_work _ _ _) ih
  apply le_trans (u _)
  cases f with
  | exec c => cases c <;> simp [operands,bill,price] <;> omega
  | iter _ _ n => cases n <;> simp [operands,bill]

theorem generates (h : Stable K W s) (p : due K s.todo ≤ A) :
    machineStep K W ((base K W+1)*A) s = step K W s := by
  rcases s with ⟨_|⟨f,fs⟩,m⟩
  · rfl
  obtain ⟨a,_,c⟩ := h
  change Within m _ at a
  have b := c _ List.mem_cons_self
  have d : bill K f ≤ A := by
    have t := amortized K W m fs f
    change due K (f::fs) ≤ A at p
    omega
  cases f with
  | exec cmd =>
    cases cmd with
    | skip | seq => rfl
    | put s i j k v =>
      simp only [bill,price] at d
      simp only [machineStep,generated,step,dispatch,
        calc_ok a (show nodes i ≤ A by omega),calc_ok a (show nodes j ≤ A by omega),
        calc_ok a (show nodes k ≤ A by omega),calc_ok a (show nodes v ≤ A by omega)]
    | cond t _ _ | loop _ t _ _ | guard t | call _ t | finish t =>
      simp only [bill,price] at d
      simp only [machineStep,generated,step,dispatch,calc_ok a (show nodes t ≤ A by omega)]
  | iter name i n g body =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [Bound] at b
      rw [bill] at d
      have hp := a.push_counter name (show i ≤ K by omega)
      simp only [machineStep,generated,step,dispatch,calc_ok hp (show nodes g ≤ A by omega)]

end FixedPoint.Online
