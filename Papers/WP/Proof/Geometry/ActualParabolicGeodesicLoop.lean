import Papers.WP.Proof.Geometry.ActualCuspCutoff.BorelHyperbolicSegment
import Papers.WP.Proof.Geometry.ActualCuspOccupationEvent
import Papers.WP.Proof.Geometry.ActualUnitCuspOldWindow
import Papers.WP.Proof.Geometry.HyperbolicPositiveLength

/-! A unit cusp is detected by a genuine based geodesic loop in the original
surface. The loop has exactly the length of its lifted geodesic segment. -/

noncomputable section
set_option autoImplicit false
open Set Metric
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.Geometry.HyperbolicCusps

open HyperbolicModel HyperbolicModel.FreeLoops HyperbolicModel.Axial.AxisClassification
open WP.External.ShortLoopStraighteningGeometry WP.V5.Spectral.PlanarCutoffs
open WP.V5.Spectral.ActualFilledNormal

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private theorem basedDeckSegment_lipschitz (x y : ℍ) :
    LipschitzWith ⟨dist x y, dist_nonneg⟩ (borelHyperbolicSegment x y) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rw [(borelHyperbolicSegment_spec x y).2.2.2.1 s t, Real.dist_eq]
  exact le_of_eq (mul_comm _ _)

private def basedDeckSegment (x y : ℍ) : C(unitInterval, ℍ) :=
  ⟨fun t => borelHyperbolicSegment x y t,
    (basedDeckSegment_lipschitz x y).continuous.comp continuous_subtype_val⟩

/-- Project the actual constant-speed segment from the chosen lift to its
translated lift. Its closedness uses the original quotient relation. -/
def actualBasedDeckGeodesicLoop (γ : Γ) (x : ℍ) : ClosedLoop (OrbitSurface Γ) where
  map := ⟨OrbitSurface.projection Γ ∘ basedDeckSegment x (γ • x),
    (OrbitSurface.continuous_projection Γ).comp (basedDeckSegment x (γ • x)).continuous⟩
  closed := by
    change OrbitSurface.projection Γ (borelHyperbolicSegment x (γ • x) 0) =
      OrbitSurface.projection Γ (borelHyperbolicSegment x (γ • x) 1)
    rw [(borelHyperbolicSegment_spec x (γ • x)).1,
      (borelHyperbolicSegment_spec x (γ • x)).2.1, OrbitSurface.projection_smul]

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- Its literal lift starts at the chosen base and ends at the translated
base, with the exact constant-speed distance formula throughout. -/
theorem actual_based_deck_geodesic_loop_lift (γ : Γ) (x : ℍ) :
    ∃ F : C(unitInterval, ℍ), F 0 = x ∧ F 1 = γ • x ∧
      (∀ t : unitInterval, OrbitSurface.projection Γ (F t) =
        (actualBasedDeckGeodesicLoop Γ γ x).map t) ∧
      ∀ s t : unitInterval, dist (F s) (F t) = |(s : ℝ) - t| * dist x (γ • x) := by
  let F := basedDeckSegment x (γ • x)
  have h := borelHyperbolicSegment_spec x (γ • x)
  exact ⟨F, h.1, h.2.1, fun _ => rfl, fun s t => h.2.2.2.1 s t⟩

/-- The path has its literal ambient variation. The lifted lower bound
uses true isometric sheets, so the loop closing downstairs loses no length. -/
theorem actual_based_deck_geodesic_loop_length (γ : Γ) (x : ℍ) :
    (actualBasedDeckGeodesicLoop Γ γ x).length = ENNReal.ofReal (dist x (γ • x)) := by
  let y : ℍ := γ • x
  let K : NNReal := ⟨dist x y, dist_nonneg⟩
  change eVariationOn (OrbitSurface.projection Γ ∘ basedDeckSegment x y) univ = _
  apply le_antisymm
  · have hLip : LipschitzWith K (OrbitSurface.projection Γ ∘ borelHyperbolicSegment x y) := by
      apply LipschitzWith.of_dist_le_mul
      intro s t
      exact (OrbitSurface.dist_projection_le Γ _ _).trans
        ((basedDeckSegment_lipschitz x y).dist_le_mul s t)
    have h := hLip.lipschitzOnWith.comp_eVariationOn_le
      (g := fun t : unitInterval => (t : ℝ)) (s := univ) (mapsTo_univ _ _)
    rw [eVariationOn_unitInterval_val, mul_one, ENNReal.coe_nnreal_eq] at h
    exact h
  · have h := edist_le_projected_variation Γ (basedDeckSegment x y)
    change edist (borelHyperbolicSegment x y 0) (borelHyperbolicSegment x y 1) ≤ _ at h
    rw [(borelHyperbolicSegment_spec x y).1, (borelHyperbolicSegment_spec x y).2.1,
      edist_dist] at h
    exact h

/-- Exact based geodesic-loop formula in the original period coordinates. -/
theorem actual_based_parabolic_geodesic_loop_length (γ : Γ) (P : SL(2,ℝ)) (t : ℝ)
    (hA : ∀ z : ℍ, γ • (P • z) = P • (t +ᵥ z)) (z : ℍ) :
    (actualBasedDeckGeodesicLoop Γ γ (P • z)).length =
      ENNReal.ofReal (2 * Real.arsinh (|t| / (2 * z.im))) := by
  rw [actual_based_deck_geodesic_loop_length, hA, (isometry_smul ℍ P).dist_eq,
    horizontal_displacement]

/-- In the actual open unit cusp there is a genuine nonidentity parabolic
based geodesic loop shorter than the unit threshold. Its entire image stays
inside the unit neighborhood. Nonprimitive powers give the same criterion. -/
theorem actual_unit_cusp_iff_short_based_parabolic_geodesic_loop (x : ℍ) :
    (∃ c : ParabolicCuspClass Γ,
      OrbitSurface.projection Γ x ∈ cuspClassRegionAt Γ unitCuspCut c) ↔
      ∃ γ : Γ, γ ≠ 1 ∧ |Matrix.trace (γ : SL(2,ℝ)).val| = 2 ∧
        (actualBasedDeckGeodesicLoop Γ γ x).length < ENNReal.ofReal (2 * unitCuspCut) ∧
        ∀ t : unitInterval, (actualBasedDeckGeodesicLoop Γ γ x).map t ∈
          ball (OrbitSurface.projection Γ x) 1 := by
  apply (old_point_in_open_cusp_iff_short_primitive Γ x unitCuspCut).trans
  apply (primitive_short_parabolic_iff_short_parabolic Γ x (2 * unitCuspCut)).trans
  have hCut : 0 < 2 * unitCuspCut := mul_pos (by norm_num) unitCuspCut_pos
  constructor
  · rintro ⟨γ,hγ,hTrace,hShort⟩
    refine ⟨γ,hγ,hTrace,?_,?_⟩
    · rw [actual_based_deck_geodesic_loop_length]
      exact (ENNReal.ofReal_lt_ofReal_iff hCut).mpr hShort
    · intro t
      change dist (OrbitSurface.projection Γ (borelHyperbolicSegment x (γ • x) t))
        (OrbitSurface.projection Γ x) < 1
      apply (OrbitSurface.dist_projection_le Γ _ _).trans_lt
      have h := (borelHyperbolicSegment_spec x (γ • x)).2.2.2.1 (t : ℝ) 0
      rw [(borelHyperbolicSegment_spec x (γ • x)).1,sub_zero,abs_of_nonneg t.property.1] at h
      rw [h]
      exact (mul_le_of_le_one_left dist_nonneg t.property.2).trans_lt
        (hShort.trans (by linarith [unitCuspCut_lt_half]))
  · rintro ⟨γ,hγ,hTrace,hShort,_⟩
    rw [actual_based_deck_geodesic_loop_length] at hShort
    exact ⟨γ,hγ,hTrace,(ENNReal.ofReal_lt_ofReal_iff hCut).mp hShort⟩

end WP.Geometry.HyperbolicCusps
