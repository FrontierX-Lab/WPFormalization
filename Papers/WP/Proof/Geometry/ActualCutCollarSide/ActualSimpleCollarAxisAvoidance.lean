import Papers.WP.Proof.Geometry.ActualPhysicalHalfCollarArea.ActualSmallCircumferenceCollarWidth

/-! Away from radial coordinate zero, the genuine embedded simple collar
does not meet its original closed geodesic. The actual cyclic quotient and
ambient inclusion prove this; no prescribed cut-side equality is assumed. -/

noncomputable section

open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FermiCollar

open WP.Geometry.HyperbolicModel Axial Axial.Classification Axial.CyclicCoordinates
open WP.Geometry.HyperbolicCollar WP.External.ShortLoopStraighteningGeometry

theorem actual_upstairs_distance_Fermi (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|)
    (z : ℍ) :
    infDist z (range (hyperbolicAxis A hA)) = |(axialFermiChart A hA z).1| := by
  rw [infDist_hyperbolicAxis, axialFermiChart_formula]
  dsimp only
  by_cases hx : 0 ≤ (coordinates A hA z).1
  · rw [abs_of_nonneg hx, abs_of_nonneg (Real.arsinh_nonneg_iff.mpr hx)]
  · have hx' := lt_of_not_ge hx
    rw [abs_of_neg hx', Real.arsinh_neg, abs_of_neg (Real.arsinh_neg_iff.mpr hx')]

theorem actual_cyclic_distance_Fermi (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|)
    [DiscreteTopology (Subgroup.zpowers A)] (z : ℍ) :
    infDist (OrbitSurface.projection (Subgroup.zpowers A) z)
      (OrbitSurface.projection (Subgroup.zpowers A) '' range (hyperbolicAxis A hA)) =
      |(axialFermiChart A hA z).1| := by
  rw [infDist_cyclic_axis, axialFermiChart_formula]
  dsimp only
  by_cases hx : 0 ≤ (coordinates A hA z).1
  · rw [abs_of_nonneg hx, abs_of_nonneg (Real.arsinh_nonneg_iff.mpr hx)]
  · have hx' := lt_of_not_ge hx
    rw [abs_of_neg hx', Real.arsinh_neg, abs_of_neg (Real.arsinh_neg_iff.mpr hx')]

theorem actual_simple_collar_not_axis (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (f : ClosedLoop (OrbitSurface Gamma)) (hf : f.Simple)
    (F : C(unitInterval, ℍ)) (hF : ∀ t, OrbitSurface.projection Gamma (F t) = f.map t)
    (gamma : Gamma) (hend : F 1 = (gamma : SL(2, ℝ)) • F 0)
    (hgamma : 2 < |Matrix.trace (gamma : SL(2, ℝ)).val|) (z : ℍ)
    (hwidth : |(axialFermiChart gamma hgamma z).1| <
      Real.arsinh (1 / Real.sinh (translationLength gamma / 2)))
    (hzero : (axialFermiChart gamma hgamma z).1 ≠ 0) :
    OrbitSurface.projection Gamma z ∉
      OrbitSurface.projection Gamma '' range (hyperbolicAxis gamma hgamma) := by
  let _cyclicDiscrete : DiscreteTopology (Subgroup.zpowers (gamma : SL(2, ℝ))) :=
    cyclic_discreteTopology gamma hgamma
  let _cyclicFree : IsCancelSMul (Subgroup.zpowers (gamma : SL(2, ℝ))) ℍ :=
    cyclic_isCancelSMul gamma hgamma
  let w := Real.arsinh (1 / Real.sinh (translationLength gamma / 2))
  have hw : 0 < w := Real.arsinh_pos_iff.mpr
    (one_div_pos.mpr (Real.sinh_pos_iff.mpr (by
      linarith [translationLength_pos gamma hgamma])))
  have hz : OrbitSurface.projection (Subgroup.zpowers (gamma : SL(2, ℝ))) z ∈
      cyclicTube gamma hgamma w := by
    change infDist _ _ < w
    rw [actual_cyclic_distance_Fermi]
    exact hwidth
  rintro ⟨x, ⟨t, rfl⟩, he⟩
  have ht : OrbitSurface.projection (Subgroup.zpowers (gamma : SL(2, ℝ)))
      (hyperbolicAxis gamma hgamma t) ∈ cyclicTube gamma hgamma w := by
    change infDist _ _ < w
    rw [infDist_zero_of_mem (mem_image_of_mem _ (mem_range_self t))]
    exact hw
  have heq := simple_lift_cyclicInclusion_injOn Gamma f hf F hF gamma hend hgamma hz ht he.symm
  have hm : OrbitSurface.projection (Subgroup.zpowers (gamma : SL(2, ℝ))) z ∈
      OrbitSurface.projection (Subgroup.zpowers (gamma : SL(2, ℝ))) ''
        range (hyperbolicAxis gamma hgamma) := ⟨_, mem_range_self t, heq.symm⟩
  have hd := infDist_zero_of_mem hm
  rw [actual_cyclic_distance_Fermi] at hd
  exact (abs_ne_zero.mpr hzero) hd

end WP.V5.Stage1.FermiCollar
