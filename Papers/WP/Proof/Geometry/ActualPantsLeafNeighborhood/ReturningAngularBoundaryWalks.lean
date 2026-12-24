import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.ReturningSurgeryDartCycles
import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.ThreeDartAngularOrder

/-! At a same-shore return, the original outgoing directions at both
vertices determine the three actual boundary walks. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Stage1.LeafNeighborhood

open Set Function WP.Critical.ShortConfiguration WP.V5.Stage1.GeodesicNeighborhood

open Classical in
/-- The two directed cuff subarcs are edges 0 and 1, and the return arm
is edge 2. At both vertices the arm lies in the same positively oriented
side of the forward cuff direction, so the actual boundary walks have
the prescribed cuff and corner darts. -/
theorem actual_returning_same_shore_boundaries_of_angular_orders
    {X : Type*} [MetricSpace X] (N : EmbeddedNetwork.{_, 0} X)
    (angle : ∀ z : X, DartAt N z → ℝ) (h : ∀ z, Injective (angle z))
    (edge : Fin 3 ≃ N.Edge) (p q : X) (dP : Fin 3 ≃ DartAt N p) (dQ : Fin 3 ≃ DartAt N q)
    (hP : ∀ i, (dP i).val = (![ (edge 0,false), (edge 2,false), (edge 1,true)]
      : Fin 3 → NetworkDart N) i)
    (hQ : ∀ i, (dQ i).val = (![ (edge 1,false), (edge 2,true), (edge 0,true)]
      : Fin 3 → NetworkDart N) i)
    (hOrderP : let a := angle p ∘ dP
      (a 0 < a 1 ∧ a 1 < a 2) ∨ (a 1 < a 2 ∧ a 2 < a 0) ∨ (a 2 < a 0 ∧ a 0 < a 1))
    (hOrderQ : let a := angle q ∘ dQ
      (a 0 < a 1 ∧ a 1 < a 2) ∨ (a 1 < a 2 ∧ a 2 < a 0) ∨ (a 2 < a 0 ∧ a 0 < a 1)) :
    let R := networkAngularRotation N angle h
    ∃ e : Fin 3 ≃ R.BoundaryCycle N, ∀ i,
      R.cycleDarts N (e i) =
        {(edge.prodCongr (Equiv.refl Bool)) (returningSameShoreBoundaryDarts (i,false)),
         (edge.prodCongr (Equiv.refl Bool)) (returningSameShoreBoundaryDarts (i,true))} := by
  intro R
  have hp := actual_three_dart_angular_successor N angle h p dP hOrderP
  have hq := actual_three_dart_angular_successor N angle h q dQ hOrderQ
  simp only [hP] at hp
  simp only [hQ] at hq
  apply actual_returning_same_shore_boundary_cycles N R edge
  rintro ⟨i,b⟩
  fin_cases i <;> cases b
  · exact hq 2
  · exact hp 2
  · exact hp 0
  · exact hq 1
  · exact hq 0
  · exact hp 1

end WP.V5.Stage1.LeafNeighborhood
