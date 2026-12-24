import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.ActualSameShoreCornerCarrier
import Papers.WP.Proof.Geometry.SourceCoincidentPrimitiveTraces
import Papers.WP.Proof.Geometry.CoherentPrimitiveTransport.Periodic

/-! The selected inward direction of an actual lifted cuff keeps the
literal full primitive period and the same original simple quotient. -/

noncomputable section
set_option autoImplicit false

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.Geometry.HyperbolicModel.FiniteCut

open WP.External.HyperbolicPacking PrimitiveAxisBridge Axial FreeLoops
open WP.V5.Stage1.PrimitiveTransport

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

omit [DiscreteTopology Δ] in
/-- The chosen inward orientation has the same entire original lifted
line as the original cuff. -/
theorem actual_inward_returning_frame_range (z : ℍ) (c : Classes.Primitive Δ) (g : Δ) :
    range (conjugateAxis (actualInwardReturningFrame Δ z c g)) = axisLift Δ c g := by
  unfold actualInwardReturningFrame
  split
  · exact (axisLift_eq_normalized Δ c g).symm
  · rw [WP.Geometry.HyperbolicCollar.range_conjugateAxis_quarterTurn, ← axisLift_eq_normalized]

omit [DiscreteTopology Δ] in
/-- Changing the origin or direction of a named original cuff leaves
its exact physical fundamental period and simple trace intact. -/
theorem actual_inward_returning_cuff_period
    (z : ℍ) (c : Classes.Primitive Δ) (g : Δ) (s : ℝ)
    (hs : InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c))) :
    let u (r : ℝ) := conjugateAxis (actualInwardReturningFrame Δ z c g) (s+r)
    Periodic (OrbitSurface.projection Δ ∘ u) (Classes.length Δ c) ∧
      InjOn (OrbitSurface.projection Δ ∘ u) (Ico 0 (Classes.length Δ c)) := by
  intro u
  let f := OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis
  let h := OrbitSurface.projection Δ ∘ u
  let L := Classes.length Δ c
  have hL : 0 < L := Classes.length_pos Δ c
  have hf : Periodic f L := rawAxis_projected_periodic Δ (Classes.representative Δ c)
  have hu : Isometry u := (isometry_conjugateAxis _).comp (isometry_add_left s)
  have hRange : range u = range (cutLiftAxis Δ c g) := by
    rw [cutLiftAxis_range,← actual_inward_returning_frame_range Δ z c g]
    have ht : Surjective (fun r : ℝ => s+r) := fun r => ⟨r-s,by ring⟩
    change range (conjugateAxis (actualInwardReturningFrame Δ z c g) ∘
      (fun r : ℝ => s+r)) = _
    exact ht.range_comp _
  obtain ⟨v,hv | hv⟩ := actual_coincident_axis_parameters
    (cutLiftAxis Δ c g) u (cutLiftAxis_isometry Δ c g) hu hRange.subset
  · have hRead (t : ℝ) : h t = f (v+t) := by
      change OrbitSurface.projection Δ (u t) = _
      rw [hv]
      exact OrbitSurface.projection_smul Δ g _
    refine ⟨?_,?_⟩
    · intro t
      change h (t+L) = h t
      rw [hRead,hRead,← add_assoc,hf]
    · apply FreeLoops.injOn_Ico_of_period_congruence _ L hL
      intro x y hxy
      change h x = h y at hxy
      rw [hRead,hRead] at hxy
      obtain ⟨n,hn⟩ := period_congruence_of_injOn f L hL hf hs _ _ hxy
      exact ⟨n,by linarith⟩
  · have hRead (t : ℝ) : h t = f (v-t) := by
      change OrbitSurface.projection Δ (u t) = _
      rw [hv]
      exact OrbitSurface.projection_smul Δ g _
    refine ⟨?_,?_⟩
    · intro t
      change h (t+L) = h t
      rw [hRead,hRead,show v-(t+L) = v-t-L by ring]
      exact hf.sub_eq _
    · apply FreeLoops.injOn_Ico_of_period_congruence _ L hL
      intro x y hxy
      change h x = h y at hxy
      rw [hRead,hRead] at hxy
      obtain ⟨n,hn⟩ := period_congruence_of_injOn f L hL hf hs _ _ hxy
      refine ⟨-n,?_⟩
      rw [Int.cast_neg]
      linarith

end WP.Geometry.HyperbolicModel.FiniteCut
