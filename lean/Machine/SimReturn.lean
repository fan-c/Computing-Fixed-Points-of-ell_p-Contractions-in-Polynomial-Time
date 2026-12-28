import Machine.SimMap

namespace FixedPoint.Online.Proof
open Check
variable {S : Type} {p : Env S} {a : Point S} {x : List ℚ} {d : ℕ}

theorem packet_eq {m : Mem} (len : x.length = d)
    (wire : ∀ i, i < d → fetch ⟨"1/wire",i,0,0⟩ m.heap = part x i) :
    data m d = x := by
  apply List.ext_getElem
  · simp [data,len]
  intro i _ hi
  have h : i < d := by omega
  simp [data,wire i h,part,List.getElem?_eq_getElem hi]

@[simp] theorem same_name {n : String} {i j k a b c : ℕ} :
    (Key.mk n i j k == Key.mk n a b c) = (i == a && j == b && k == c) := by
  change ((n == n && (i == a && (j == b && k == c)))) = _
  simp [Bool.and_assoc]

def copyOut (e : E) : C :=
  block [times "j" (r "d") (send (r "j") e),.finish (r "d")]

def advanceWire (a : Point S) (i : ℕ) (q : ℚ) : Point S :=
  (a.set "j" i).write ⟨"1/wire",i,0,0⟩ q

/-- The only register views needed by the final linear copy. -/
inductive Source where
  | signed (row : ℕ)
  | finite

def Source.read : Source → E
  | .signed _ => Signed.x (r "winner") (r "j")
  | .finite => at₁ "point" (r "j")

def Source.on (s : Source) (m : Mem) (x : List ℚ) : Prop :=
  match s with
  | .signed i => val m (r "winner") = i ∧
    ∀ k, k < x.length → fetch ⟨"2/x",i,k,0⟩ m.heap = part x k
  | .finite => ∀ k, k < x.length → fetch ⟨"1/point",k,0,0⟩ m.heap = part x k

theorem read_at {s : Source} {i : ℕ} (src : s.on a.mem x) (hi : i < x.length) :
    val (a.set "j" i).mem s.read = part x i := by
  cases s with
  | finite =>
    change fetch ⟨"1/point",⌊(i:ℚ)⌋₊,0,0⟩ a.mem.heap = _
    rw [Nat.floor_natCast]
    exact src i hi
  | signed row =>
    change fetch ⟨"2/x",⌊val a.mem (r "winner")⌋₊,⌊(i:ℚ)⌋₊,0⟩ a.mem.heap = _
    rw [src.1,Nat.floor_natCast,Nat.floor_natCast]
    exact src.2 i hi

theorem stable {s : Source} {i : ℕ} {q : ℚ} (src : s.on a.mem x) :
    s.on (advanceWire a i q).mem x := by
  cases s with
  | finite => exact fun k hk => src k hk
  | signed row => exact ⟨src.1,fun k hk => src.2 k hk⟩

theorem wire_prefix {i : ℕ}
    (w : ∀ j, j < i → fetch ⟨"1/wire",j,0,0⟩ a.mem.heap = part x j) :
    ∀ j, j < i+1 → fetch ⟨"1/wire",j,0,0⟩ (advanceWire a i (part x i)).mem.heap = part x j := by
  intro j hj
  change (if Key.mk "1/wire" j 0 0 == Key.mk "1/wire" i 0 0 then part x i
          else fetch ⟨"1/wire",j,0,0⟩ a.mem.heap) = _
  by_cases h : j = i
  · simp [h]
  · simp [h,w j (by omega)]

theorem return_safe {s : Source} {t : List Frame}
    (src : s.on a.mem x) (dim : val a.mem (r "d") = (x.length:ℚ)) (sm : x.length ≤ p.K)
    (word : ∀ j : Fin x.length, bitsOK p.W (part x j))
    (passed : audit p.x a.past x) : Safe p (.exec (copyOut s.read)::t) a := by
  let body := send (r "j") s.read
  let rest := Frame.exec (block [.finish (r "d")])::t
  have go (n i : ℕ) (b : Point S) (eq : i+n=x.length) (view : s.on b.mem x)
      (l : val b.mem (r "d") = (x.length:ℚ)) (v : audit p.x b.past x)
      (w : ∀ j, j < i → fetch ⟨"1/wire",j,0,0⟩ b.mem.heap = part x j) :
      Safe p (.iter "j" i n 1 body::rest) b := by
    induction n generalizing i b with
    | zero =>
      rw [Nat.add_zero] at eq
      subst i
      have k := packet_eq (m:=b.mem) rfl w
      have d : ⌊val b.mem (r "d")⌋₊ = x.length := by rw [l,Nat.floor_natCast]
      exact .internal (t:=rest) rfl rfl rfl
        (.cons (.finish (d.le.trans sm) (by rw [d,k];exact v)))
    | succ n ih =>
      have hi : i < x.length := by omega
      have u : Runs p body (b.set "j" i) (advanceWire b i (part x i)) :=
        Runs.put (by change ⌊(i:ℚ)⌋₊ = i;rw [Nat.floor_natCast]) rfl rfl
          (read_at view hi) (word ⟨i,hi⟩)
      exact .tick ((u _).close (ih (i+1) _ (by omega) (stable view) l v (wire_prefix w)))
  exact .cons (.enter (by rw [dim,Nat.floor_natCast]) sm (go x.length 0 a (by simp)
    src dim passed (fun _ h => False.elim (Nat.not_lt_zero _ h))))

end FixedPoint.Online.Proof
