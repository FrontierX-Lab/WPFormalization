import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.ActualVertexRailGeometry
import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.KleinExtendedDartRay

/-! The two end charts of any actual edge refer to its original oriented
geodesic and agree by a single real deck change along the full edge. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.Stage1.GeodesicNeighborhood

open WP.Critical.ShortConfiguration WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet

/-- Whole-edge coordinates in the initial vertex sheet and the exact
deck change to the terminal vertex sheet for the reversed original dart. -/
theorem exists_actual_edge_endpoint_charts {Γ : Subgroup SL(2, ℝ)}
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (N : EmbeddedNetwork.{0, 0} (OrbitSurface Γ)) (R : NetworkRotation N) (e : N.Edge)
    (a : DartAt N (dartStart N (e,false)) → ℝ) (b : DartAt N (dartStart N (e,true)) → ℝ)
    (C₀ : ActualVertexRailChart N R (dartStart N (e,false)) a)
    (C₁ : ActualVertexRailChart N R (dartStart N (e,true)) b) :
    ∃ (i : Fin C₀.n) (j : Fin C₁.n) (γ : Γ)
      (E : Icc (0 : ℝ) (N.finish e-N.start e) ≃ₜ I),
      (C₀.dart i).val = (e,false) ∧ (C₁.dart j).val = (e,true) ∧
      (∀ t, γ • C₁.lift j ((N.finish e-N.start e)-t) = C₀.lift i t) ∧
      E ⟨0,le_rfl,sub_nonneg.mpr (N.interval_pos e).le⟩ = 0 ∧
      E ⟨N.finish e-N.start e,sub_nonneg.mpr (N.interval_pos e).le,le_rfl⟩ = 1 ∧
      ∀ t, klein (C₀.lift i t.val) = klein C₀.center +
        (E t).val • (klein (C₀.lift i (N.finish e-N.start e)) - klein C₀.center) := by
  let i := C₀.dart.symm ⟨(e,false),rfl⟩
  let j := C₁.dart.symm ⟨(e,true),rfl⟩
  have hi : (C₀.dart i).val = (e,false) := congrArg Subtype.val (C₀.dart.apply_symm_apply _)
  have hj : (C₁.dart j).val = (e,true) := congrArg Subtype.val (C₁.dart.apply_symm_apply _)
  have hProj₀ (t : ℝ) :
      OrbitSurface.projection Γ (C₀.lift i t) = N.curve e (dartTravel N (e,false) t) := by
    rw [C₀.lift_projection,hi]
  have hProj₁ (t : ℝ) :
      OrbitSurface.projection Γ (C₁.lift j t) = N.curve e (dartTravel N (e,true) t) := by
    rw [C₁.lift_projection,hj]
  obtain ⟨γ,hγ⟩ := actual_incident_lifts_agree_under_reversal N (e,false)
    (C₀.lift i) (C₁.lift j) (C₀.lift_isometry i).continuous (C₁.lift_isometry j).continuous
    hProj₀ hProj₁
  have hLength : 0 < N.finish e-N.start e := sub_pos.mpr (N.interval_pos e)
  obtain ⟨E,hE,hE₀,hE₁⟩ := exists_actual_klein_edge_parameter
    (C₀.lift i) (C₀.lift_isometry i) 0 (N.finish e-N.start e) hLength
  refine ⟨i,j,γ⁻¹,E,hi,hj,?_,hE₀,hE₁,?_⟩
  · intro t
    rw [←hγ t,inv_smul_smul]
  · intro t
    rw [hE,C₀.lift_zero]

end WP.V5.Stage1.GeodesicNeighborhood
