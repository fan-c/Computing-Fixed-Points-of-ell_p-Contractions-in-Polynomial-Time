import FixedPoint.RationalCenter
import FixedPoint.Review

noncomputable section
open Finset
namespace FixedPoint.RatGame
open One.Paper EAH

/-- A real ellipsoid can serve a purely rational response interface.
The ellipsoid and recovery ledger are unchanged. -/
def bridge (O : Oracle) : Engine where
  play := by
    intro I M H _ _ _ B U η q l f c d m e valid ger hd hm hη hi box
    let z := Forward.solve e valid (tagged ger hη) hd hm O hη hi box
    exact z.map (Sum.map Subtype.val fun u => ⟨fun i => (u.ms i).val,u.μ,
      u.sparse.trans (Nat.le_succ _),fun x hx => u.recovered.bound hη.le ⟨x,hx⟩⟩)

theorem bridge_rational {O : Oracle} (o : PairLaw O) : (bridge O).rational := by
  intro I M H _ _ _ B U η q l f c d m e valid ger hd hm hη hi box
    success good rat b prop
  have r (a : {a // SeenRow ger η a}) : good a.val ∧ RationalRow U a.val := by
    obtain ⟨x,hx,ha,s,eq⟩ := a.property
    have v := prop x hx (s rat b)
    rw [eq] at v
    exact v
  have z := solve_masses o b (U := U.pull (fun a : {a // SeenRow ger η a} => a.val))
    (fun a => (r a).2) e valid (tagged ger hη) hd hm hη hi box
  dsimp only [bridge,Paid.map]
  generalize (Forward.solve e valid (tagged ger hη) hd hm O hη hi box).val = t at z ⊢
  cases t with
  | inl a =>
    obtain ⟨x,hx,s,eq⟩ := a.property
    have v := prop x hx (s rat b)
    rw [eq] at v
    exact v
  | inr a =>
    exact ⟨z,fun i => (r (a.ms i)).1⟩

end FixedPoint.RatGame
