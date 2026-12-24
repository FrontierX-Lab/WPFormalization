import Papers.WP.Proof.Geometry.SimpleCollarInvariance
import Papers.WP.Proof.Geometry.CyclicCollarArea

noncomputable section
open scoped MatrixGroups UpperHalfPlane ENNReal
open Set Metric MeasureTheory
open WP.External.ShortLoopStraighteningGeometry

namespace WP.Geometry.HyperbolicCollar
open HyperbolicModel Axial Classification CyclicCoordinates

/-- Metric tubes commute with the actual quotient projection. No invariance
of the central set and no embeddedness of the projected tube are assumed. -/
theorem projection_image_metric_tube (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    (S : Set ℍ) (hS : S.Nonempty) (r : ℝ) :
    OrbitSurface.projection Γ '' {z | infDist z S < r} =
      {p | infDist p (OrbitSurface.projection Γ '' S) < r} := by
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨y, hy, hdist⟩ := (Metric.infDist_lt_iff hS).mp hz
    exact (Metric.infDist_le_dist_of_mem (mem_image_of_mem _ hy)).trans_lt
      ((OrbitSurface.dist_projection_le Γ z y).trans_lt hdist)
  · intro hp
    obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective Γ p
    obtain ⟨q, ⟨y, hy, rfl⟩, hdist⟩ :=
      (Metric.infDist_lt_iff (hS.image (OrbitSurface.projection Γ))).mp hp
    obtain ⟨γ, hγ⟩ := OrbitSurface.exists_dist_projection_eq Γ z y
    change dist (OrbitSurface.projection Γ z) (OrbitSurface.projection Γ y) =
      dist z ((γ : SL(2, ℝ)) • y) at hγ
    refine ⟨(γ : SL(2, ℝ))⁻¹ • z, ?_, ?_⟩
    · have hsame : dist ((γ : SL(2, ℝ))⁻¹ • z) y = dist z ((γ : SL(2, ℝ)) • y) := by
        simpa only [inv_smul_smul] using
          (isometry_smul ℍ (γ : SL(2, ℝ))⁻¹).dist_eq z ((γ : SL(2, ℝ)) • y)
      apply (Metric.infDist_le_dist_of_mem hy).trans_lt
      rwa [hsame, ← hγ]
    · exact OrbitSurface.projection_smul Γ γ⁻¹ z

theorem projection_image_axisPeriodStrip (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|) (w : ℝ) :
    OrbitSurface.projection Γ '' tubePeriodStrip γ hγ w =
      {p | infDist p (OrbitSurface.projection Γ '' range (hyperbolicAxis γ hγ)) < w} := by
  rw [← projection_image_metric_tube Γ _ (range_nonempty _) w]
  apply Set.Subset.antisymm
  · rintro p ⟨z, hz, rfl⟩
    exact ⟨z, ((mem_tubePeriodStrip γ hγ z w).mp hz).1, rfl⟩
  · rintro p ⟨z, hz, rfl⟩
    change infDist z (range (hyperbolicAxis γ hγ)) < w at hz
    let n : ℤ := -toIcoDiv (translationLength_pos γ hγ) 0 (coordinates γ hγ z).2
    refine ⟨(γ : SL(2, ℝ)) ^ n • z, ?_, ?_⟩
    · rw [mem_tubePeriodStrip, infDist_hyperbolicAxis, coordinates_zpow]
      refine ⟨?_, ?_⟩
      · rwa [infDist_hyperbolicAxis] at hz
      · have hm := toIcoMod_mem_Ico (translationLength_pos γ hγ) 0 (coordinates γ hγ z).2
        simpa [n, toIcoMod, zsmul_eq_mul, sub_eq_add_neg] using hm
    · exact OrbitSurface.projection_smul Γ (γ ^ n) z

theorem simple_lift_projection_injOn_standard_strip (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (f : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple)
    (F : C(unitInterval, ℍ)) (hF : ∀ t, OrbitSurface.projection Γ (F t) = f.map t)
    (γ : Γ) (hend : F 1 = (γ : SL(2, ℝ)) • F 0)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|) :
    Set.InjOn (OrbitSurface.projection Γ)
      (tubePeriodStrip γ hγ (Real.arsinh (1 / Real.sinh (translationLength (γ : SL(2, ℝ)) / 2)))) := by
  intro z hz u hu he
  obtain ⟨b, hb⟩ := (OrbitSurface.projection_eq_iff Γ z u).mp he
  change (b : SL(2, ℝ)) • z = u at hb
  have hz' := ((mem_tubePeriodStrip γ hγ z _).mp hz).1
  have hu' := ((mem_tubePeriodStrip γ hγ u _).mp hu).1
  obtain ⟨n, hn⟩ := simple_lift_collar_identification_is_power Γ f hf F hF γ hend hγ b z hz'
    (by rw [hb]; exact hu')
  have hn' : (b : SL(2, ℝ)) = (γ : SL(2, ℝ)) ^ n := congrArg Subtype.val hn
  have hcyc : OrbitSurface.projection (Subgroup.zpowers (γ : SL(2, ℝ))) z =
      OrbitSurface.projection (Subgroup.zpowers (γ : SL(2, ℝ))) u := by
    calc
      _ = OrbitSurface.projection (Subgroup.zpowers (γ : SL(2, ℝ)))
          ((γ : SL(2, ℝ)) ^ n • z) :=
        (OrbitSurface.projection_smul (Subgroup.zpowers (γ : SL(2, ℝ)))
          ⟨_, Subgroup.zpow_mem_zpowers _ n⟩ z).symm
      _ = _ := by rw [← hn', hb]
  exact projection_injOn_tubePeriodStrip γ hγ _ hz hu hcyc

/-- Exact standard collar area on the actual ambient orbit surface of the
original simple loop. This uses the existing ambient quotient area, the
actual Poincaré metric tube, and the original physical length normalization. -/
theorem area_simple_lift_standard_collar (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (f : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple)
    (F : C(unitInterval, ℍ)) (hF : ∀ t, OrbitSurface.projection Γ (F t) = f.map t)
    (γ : Γ) (hend : F 1 = (γ : SL(2, ℝ)) • F 0)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|) :
    OrbitSurface.area Γ
      {p | infDist p (OrbitSurface.projection Γ '' range (hyperbolicAxis γ hγ)) <
        Real.arsinh (1 / Real.sinh (translationLength (γ : SL(2, ℝ)) / 2))} =
      ENNReal.ofReal (2 * translationLength (γ : SL(2, ℝ)) /
        Real.sinh (translationLength (γ : SL(2, ℝ)) / 2)) := by
  rw [← projection_image_axisPeriodStrip Γ γ hγ,
    OrbitSurface.area_image Γ (measurableSet_tubePeriodStrip γ hγ _)
      (simple_lift_projection_injOn_standard_strip Γ f hf F hF γ hend hγ),
    volume_tubePeriodStrip, Real.sinh_arsinh]
  congr 1
  ring

end WP.Geometry.HyperbolicCollar
