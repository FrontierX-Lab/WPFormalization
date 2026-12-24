import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckSingleHoroball
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfaceGauss

/-! Properness and primitive horoball returns control topological markings. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource


namespace Surface

open WP.V5.Local.BorderedWP
open Physical.Holonomy.Goldman.Periods
open scoped UpperHalfPlane Manifold MatrixGroups
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel
open Physical.Holonomy.Goldman.Periods.Filling
open WP.Geometry.Prestable Pieces
namespace Realizable

open Metric
open Forget Forget.Fibre Collision Clutch.Contract IsManifold
local notation "k₀" => Spec (CommRingCat.of ℂ)


open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis Developing
open WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.UniformCusps
open WP.V5.Spectral.CuspEuclideanArea
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
local notation "SL₂" => SL(2, ℝ)

open WP.Geometry.HyperbolicDirichlet Axial Axial.Classification Axial.AxisClassification
open WP.V5.Stage1.CoherentLift WP.V5.Task2.CriticalMoving.Joint
open WP.V5.Local.BorderedSource WP.V5.Spectral.ActualCuspCountProof
variable {Γ Λ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    [DiscreteTopology Λ] [IsCancelSMul Λ ℍ]

theorem marking_contracts [T2Space (FilledPoint Γ)] (hf : OrbitSurface.area Λ univ ≠ ⊤)
    (F : ℍ ≃ₜ ℍ) (e : Γ ≃* Λ)
    (hF : ∀ (a : Γ) z, F (a • z) = e a • F z)
    (H : OrbitSurface Γ ≃ₜ OrbitSurface Λ)
    (hH : ∀ z, OrbitSurface.projection Λ (F z) = H (OrbitSurface.projection Γ z)) :
    ContractsEnds F Γ := by
  intro c ε hε
  let r := min ε (1 / 4)
  have hr : 0 < r := lt_min hε (by norm_num)
  let K := deepParabolicTruncation Λ r
  have hk : IsCompact K := isCompact_deepParabolicTruncation Λ hf r hr
  let U := (oldPoint Γ '' (H.symm '' K))ᶜ
  have hu : U ∈ 𝓝 (newPoint Γ c) := by
    apply ((hk.image H.symm.continuous).image (continuous_oldPoint Γ)).isClosed.isOpen_compl
      |>.mem_nhds
    rintro ⟨_, _, h⟩
    exact Sum.inl_ne_inr h
  obtain ⟨δ, hd, hδ⟩ := centre_tail c hu
  rw [cuspClassRegionAt_representative] at hδ
  let a := (cuspClassPrimitive Γ c).val
  have ha : a ∈ primitiveParabolics Γ := (cuspClassPrimitive Γ c).property
  let S := displacementRegion a δ
  have ht : ∀ w ∈ F '' S, OrbitSurface.projection Λ w ∈ parabolicThinPart Λ r := by
    rintro _ ⟨z, hz, rfl⟩
    by_contra hh
    apply hδ _ ⟨z, hz, rfl⟩
    exact ⟨_, ⟨_, show OrbitSurface.projection Λ (F z) ∈ K from hh, by rw [hH,
      H.symm_apply_apply]⟩, rfl⟩
  refine ⟨δ, hd, ?_⟩
  intro z hz
  obtain ⟨b, hb, hsub⟩ := one_horoball (min_le_right _ _)
    ((displacement_preconnected a ha hd).image F F.continuous.continuousOn) ht (F z)
    ⟨z, hz, rfl⟩
  have h0 := hsub (mem_image_of_mem F (show z ∈ S from hz))
  have h1 : (e a : SL₂) • F z ∈ displacementRegion b r := by
    change e a • F z ∈ _
    rw [← hF]
    apply hsub
    apply mem_image_of_mem
    change (a : SL₂) • z ∈ displacementRegion a δ
    simpa only [zpow_one] using
      ((zpow_mem_displacementRegion a δ 1 z).mpr (show z ∈ S from hz))
  obtain ⟨n, hn⟩ := parabolic_identification_is_power Λ b hb.1 hb.2.1 hb.2.2
    r (min_le_right _ _) (e a) (F z) h0 h1
  have hp (d : Λ) (k : ℕ) (hk : 2 ≤ k) (he : d ^ k = e a) : False :=
    ha.2.2 (e.symm d) k hk (by rw [← map_pow, he, e.symm_apply_apply])
  have hn' := primitive_zpow_exponent b (e a) (fun he => ha.1
    (e.injective (he.trans (map_one e).symm))) hp n hn
  have hd' : F z ∈ displacementRegion (e a) r := by
    rcases hn' with rfl | rfl
    · rwa [hn, zpow_one]
    · rwa [hn, zpow_neg_one, Subgroup.coe_inv, displacementRegion_inv]
  change dist (F z) (F (a • z)) < _
  rw [hF]
  exact lt_of_lt_of_le hd' (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
