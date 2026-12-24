import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRealizablePlane
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinNodeModel
/-! Two specializations in a family with a singular central curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Topology
open WP.Geometry.Prestable WP.Geometry.NodeAlgebra
open WP.AlgebraicGeometry.UniversalSmoothing WP.AlgebraicGeometry.UniversalSmoothing.NodeTensor
open WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable

open ComplexEtale Sheet Smoothing Forget.Fibre.Jet PencilSlice

local notation "o" => IsLocalRing.closedPoint ℂ
local notation "k₀" => Spec (CommRingCat.of ℂ)
variable {I : Type} {L : Filter I}


variable {R : Type} [CommRing R] (a : R)
local notation "N" => NodeTensor.CoordinateRing R a
local notation "P" => Point (Spec (CommRingCat.of (N)))
local notation "V" => Point (Spec (CommRingCat.of R))
local notation "π₀" => relativeAffineNodeProjection a

theorem roots {w : I → ℂ} (h : Tendsto w L (𝓝 0)) :
    ∃ z : I → ℂ, (∀ i, z i * z i = w i) ∧ Tendsto z L (𝓝 0) := by
  choose z hz using fun i => IsAlgClosed.exists_pow_nat_eq (w i) (n := 2) (by decide)
  refine ⟨z,fun i => by rw [← sq,hz],tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
  have he (i : I) : Real.sqrt ‖w i‖ = ‖z i‖ := by
    rw [← hz,norm_pow,Real.sqrt_sq (norm_nonneg _)]
  simpa only [he,norm_zero,Real.sqrt_zero] using h.norm.sqrt

theorem to_node (t : P) (hx : pull t (first a) = 0) (hy : pull t (second a) = 0)
    (he : pull (t ≫ π₀) a = 0) {u : I → V} (hu : PointLimit u L (t ≫ π₀)) :
    ∃ w : I → P, PointLimit w L t ∧ ∀ i, w i ≫ π₀ = u i := by
  have ht := value_tendsto hu a
  rw [he] at ht
  obtain ⟨z,hz,hl⟩ := roots ht
  choose w hw hwx hwy using fun i => model_exists a (u i) (z i) (z i) (hz i)
  refine ⟨w,node_limit a ?_ ?_ ?_,hw⟩
  · simpa only [hw] using hu
  · simpa only [hwx,hx] using hl
  · simpa only [hwy,hy] using hl

theorem to_regular (t : P) (hx : pull t (first a) ≠ 0) (hy : pull t (second a) = 0)
    (he : pull (t ≫ π₀) a = 0) {u : I → V} (hu : PointLimit u L (t ≫ π₀)) :
    ∃ w : I → P, PointLimit w L t ∧ ∀ i, w i ≫ π₀ = u i := by
  let c := pull t (first a)
  have ht := (value_tendsto hu a).div_const c
  rw [he,zero_div] at ht
  choose w hw hwx hwy using fun i => model_exists a (u i) c (pull (u i) a / c)
    (mul_div_cancel₀ _ hx)
  refine ⟨w,node_limit a ?_ ?_ ?_,hw⟩
  · simpa only [hw] using hu
  · simp only [hwx]
    exact tendsto_const_nhds
  · simpa only [hwy,hy] using ht

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable
