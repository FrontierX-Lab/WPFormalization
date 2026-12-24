import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistSpeedVertical

/-! Rotating the relative position on the old chart while fixing the old curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Function Set
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.Geometry.Prestable WP.Geometry.Cohomology ComplexEtale Forget Forget.Fibre Pieces
open Collision (stable_succ)
open Surface Realizable
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicBoundary
open WP.Analysis.PlanarRegularity WP.Analysis.PlanarRegularity.Beltrami
open WP.V5.Local.ConformalWitness.FilledComplex

namespace Drop.Genus

variable {g n : ℕ} (hr : 2 < 2 * g + n) (i : Index (families (stable_succ hr)))
local notation "F" => forget hr
local notation "Q" => source hr
local notation "P₀" => domains hr
local notation "V" => Model (WP.dimension g (n + 1))
local notation "W" => Model (WP.dimension g n)
local notation "R₀" => complexify (WP.dimension g (n + 1))
local notation "idx" => Projection.onIndex F i
local notation "m₀" => Projection.onChart F i
local notation "U₀" => LocalChart.domain (FramedChart.coordinates (Q i))
local notation "A" => Pieces.curve P₀ idx
local notation "G₀" => StableMarkedFamilyOver.family (Pieces.family P₀ idx)
local notation "T" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable G₀)
local notation "o₀" y:max => LocalChart.point (FramedChart.coordinates (P₀ idx)) y
local notation "π₀" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable G₀)
local notation "mk₀" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable G₀)
local notation "p₀" => spinPosition hr (i := i)
local notation "H₀" => System.FamilyGerm (P := domains hr) (j := idx)

variable {x : Model (WP.dimension g (n + 1))}
variable {H : Model (WP.dimension g n) × ℂ →
      Point ((domains hr).family ((forget hr).onIndex i)).family.prestable.curve}
    {c : Point ((domains hr).family ((forget hr).onIndex i)).family.prestable.curve →
      Model (WP.dimension g n) × ℂ}


set_option maxHeartbeats 650000 in
-- Compose the two coordinate projections and restrict to the actual vertical tangent.
theorem spin_gap_deriv (hx : x ∈ U₀) (t : Fin n)
    (hz : (sectionAt hr t).coord i ((R₀).symm x) = 0)
    (hc : H₀ H c (m₀ x, 0)) (ht : H (m₀ x, 0) = (o₀(m₀ x)) ≫ (mk₀) t) :
    ∀ᶠ y in 𝓝 x, ∀ v, fderiv ℂ (m₀) y v = 0 →
      fderiv ℂ (spinGap hr i t c) y v = (fderiv ℂ (c ∘ (p₀)) y v).2 := by
  have hm := (F).analytic i x hx
  have hp := (spin_position_plot hr i hx t hz hc ht).1
  have ha := spin_retained_analytic hr i hx t hc ht
  filter_upwards [hm.eventually_analyticAt,hp.eventually_analyticAt,
    hm.continuousAt.eventually ha.eventually_analyticAt] with y hy hp' ha'
  intro v hv
  have hh := (hasFDerivAt_snd.comp y hp'.differentiableAt.hasFDerivAt).sub
    (ha'.differentiableAt.hasFDerivAt.comp y hy.differentiableAt.hasFDerivAt)
  have he : fderiv ℂ (spinGap hr i t c) y = _ := hh.fderiv
  rw [he,sub_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,hv,map_zero,sub_zero]
  rfl

set_option maxHeartbeats 650000 in
-- Normalize a vertical frame by a complex coordinate on the retained fibre.
theorem spin_gap_frame (hx : x ∈ U₀) (t : Fin n)
    (hz : (sectionAt hr t).coord i ((R₀).symm x) = 0)
    (hc : H₀ H c (m₀ x, 0)) (ht : H (m₀ x, 0) = (o₀(m₀ x)) ≫ (mk₀) t)
    (hs : Smooth (A (m₀ x)).prestable.projection) :
    ∃ Y : V → V, AnalyticAt ℂ Y x ∧ ∀ᶠ y in 𝓝 x,
      fderiv ℂ (m₀) y (Y y) = 0 ∧
      (fderiv ℂ (c ∘ (p₀)) y (Y y)).2 = spinRate (spinGap hr i t c y) ∧
      fderiv ℂ (spinGap hr i t c) y (Y y) = spinRate (spinGap hr i t c y) := by
  obtain ⟨v,hv,hw⟩ := spin_gap_vertical hr i hx t hz hc ht hs
  have hrk := (F).rank_smooth hr (atlas hr) (atlas (stable_succ hr)) i hx hs
  have ha := (spin_gap_analytic hr i hx t hz hc ht).1
  obtain ⟨Y,hY,hd⟩ := Transverse.pair_frame (Collision.dimension_succ hr)
    ((F).analytic i x hx) ha hrk v hv hw
  refine ⟨fun y => spinRate (spinGap hr i t c y) • Y y,(ha.mul analyticAt_const).smul hY,?_⟩
  filter_upwards [hd,spin_gap_deriv hr i hx t hz hc ht] with y hy he
  have hm : fderiv ℂ (m₀) y (spinRate (spinGap hr i t c y) • Y y) = 0 := by
    rw [map_smul,hy.1,smul_zero]
  have hb : fderiv ℂ (spinGap hr i t c) y (spinRate (spinGap hr i t c y) • Y y) =
      spinRate (spinGap hr i t c y) := by
    rw [map_smul,hy.2.1,smul_eq_mul,mul_one]
  exact ⟨hm,(he _ hm).symm.trans hb,hb⟩

end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
