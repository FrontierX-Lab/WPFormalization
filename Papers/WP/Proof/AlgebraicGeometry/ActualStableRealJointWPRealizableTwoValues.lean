import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRealizableSpecialize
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

theorem two_limits (t : P) (hx : pull t (first a) = 0) (hy : pull t (second a) = 0)
    (he : pull (t ≫ π₀) a = 0) {u : I → V} (hu : PointLimit u L (t ≫ π₀))
    {Q : P → Prop} (hQ : ∀ᶠ w in around t, Q w) :
    ∃ (w : P) (b c : I → P), Q w ∧ pull w (first a) ≠ 0 ∧
      PointLimit b L t ∧ PointLimit c L w ∧
      (∀ i, b i ≫ π₀ = u i) ∧ (∀ i, c i ≫ π₀ = u i) := by
  obtain ⟨b,hb,hb'⟩ := to_node a t hx hy he hu
  obtain ⟨r,hr,h⟩ := model_image a t hx hy hQ
  let z := ((r / 2 : ℝ) : ℂ)
  have hz : ‖z‖ = r / 2 := by rw [Complex.norm_real,Real.norm_of_nonneg (half_pos hr).le]
  obtain ⟨w,hw,hw',hw₁,hw₂⟩ := here h z 0 (hz.trans_lt (half_lt_self hr))
    (by simpa using hr) (by rw [mul_zero,he])
  have hn : pull w (first a) ≠ 0 := by
    rw [hw₁,← norm_pos_iff,hz]
    exact half_pos hr
  have hl : PointLimit u L (w ≫ π₀) := by rwa [hw']
  obtain ⟨c,hc,hc'⟩ := to_regular a w hn hw₂ (by rwa [hw']) hl
  exact ⟨w,b,c,hw,hn,hb,hc,hb',hc'⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable
