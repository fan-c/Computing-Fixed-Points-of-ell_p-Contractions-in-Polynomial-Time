import Machine.BitRank

noncomputable section
namespace FixedPoint.Bits.Signed
open One One.Paper
variable {J : Type} [Fintype J] [Nonempty J] [DecidableEq J] {P : Input J}
  (L : BasicLP) (Y : Feed P)

inductive History : (J → Raw) → ℕ → ℕ → (J → ℝ) → Prop where
  | done {w} (i) (h : check L Y (mode w) i) : History w 1 (charge L Y (mode w)) ((play L Y (mode w)).x i)
  | next {w n c x} (h : (play L Y (mode w)).missed)
      (rest : History (next w (play L Y (mode w)).box) n c x) : History w (n+1) (charge L Y (mode w)+c) x

structure Result (w : J → Raw) where
  n : ℕ
  q : ℕ
  x : J → ℝ
  trace : History L Y w n q x

def loop : (fuel t : ℕ) → (w : J → Raw) → Live P (axes w) t →
    t + fuel = rounds P → Result L Y w
  | 0, _, _, hist, time => False.elim (hist.time.ne (by simpa using time))
  | fuel+1,t,w,hist,time => by
    by_cases ok : ∃ i, check L Y (mode w) i
    · let i := Scan.first (check L Y (mode w)) ok
      exact ⟨1,charge L Y (mode w),(play L Y (mode w)).x i.val,.done _ i.property⟩
    · have h : (play L Y (mode w)).missed := fun i => lt_of_not_ge fun e => ok ⟨i,e⟩
      let r := loop fuel (t+1) _ (advance w (play L Y (mode w)) hist h) (by omega)
      exact ⟨r.n+1,charge L Y (mode w)+r.q,r.x,.next h r.trace⟩

def solve := loop L Y (rounds P) 0 (fun _ => Raw.start) (uniformLive P) (Nat.zero_add _)

theorem History.sound {w n q x} (r : History L Y w n q x) {t : ℕ} (l : Live P (axes w) t) :
    InCube x ∧ dist₁ (P.F x) x ≤ P.ε ∧ t+n ≤ rounds P ∧ q ≤ n*perRound P := by
  induction r generalizing t with
  | @done w i h =>
    exact ⟨(play L Y (mode w)).cube i,accept _ ((play L Y (mode w)).cube i) h,l.time,
      by rw [one_mul];exact cost L Y (mode w)⟩
  | @next w n q x h _ ih =>
    obtain ⟨c,r,f,g⟩ := ih (advance w (play L Y (mode w)) l h)
    exact ⟨c,r,by omega,by rw [Nat.succ_mul,add_comm (charge L Y (mode w))];exact Nat.add_le_add g (cost L Y (mode w))⟩

theorem endpoint :
    let a := solve L Y
    InCube a.x ∧ dist₁ (P.F a.x) a.x ≤ P.ε ∧ a.n ≤ rounds P ∧
      a.n*(plan P).K ≤ rounds P*(plan P).K ∧ a.q ≤ rounds P*perRound P := by
  intro a
  obtain ⟨c,r,t,q⟩ := History.sound L Y a.trace (uniformLive P)
  simp only [zero_add] at t
  exact ⟨c,r,t,Nat.mul_le_mul_right _ t,q.trans (Nat.mul_le_mul_right _ t)⟩

end FixedPoint.Bits.Signed
