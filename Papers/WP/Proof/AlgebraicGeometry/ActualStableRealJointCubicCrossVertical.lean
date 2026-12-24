import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinWaistWeights

/-! The size of any normalized vertical vector in the actual two-mark coordinate. -/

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

namespace Drop.MeasuredCut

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
local notation "p₀" => Genus.spinPosition hr (i := i)
local notation "H₀" => System.FamilyGerm (P := domains hr) (j := idx)

variable {H : Model (WP.dimension g n) × ℂ →
      Point ((domains hr).family ((forget hr).onIndex i)).family.prestable.curve}
    {c : Point ((domains hr).family ((forget hr).onIndex i)).family.prestable.curve →
      Model (WP.dimension g n) × ℂ}

local notation "V₀" => RealModel (WP.dimension g (n + 1))

open Physical OpenSmoothChartArrows WP.External Weak Physical.Boundary
local notation "Y₀" => realDiagram (arrows hr)
local notation "τ" => (2 * (Real.pi : ℂ) * Complex.I)
variable {hr} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a)



set_option maxHeartbeats 1050000 in
-- Use the complex kernel frame to identify the real vector before estimating the unit.
theorem cross_vertical {b : V₀} (hb : b ∈ (Y₀).chart i)
    (hz : (sectionAt hr t).coord i b = 0)
    (hc : H₀ H c (m₀ ((R₀) b), 0))
    (ht : H (m₀ ((R₀) b), 0) = (o₀(m₀ ((R₀) b))) ≫ (mk₀) t) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ y in 𝓝 b, ∀ v : V₀,
      fderiv ℝ ((F).chartMap i) y v = 0 →
      fderiv ℝ ((sectionAt hr t).coord i) y v = spinRate ((sectionAt hr t).coord i y) →
      ‖v‖ ≤ B * ‖Genus.spinGap hr i t c ((R₀) y)‖ := by
  have hx : (R₀) b ∈ U₀ := hb
  have hz' : (sectionAt hr t).coord i ((R₀).symm ((R₀) b)) = 0 := by simpa using hz
  obtain ⟨Y,hY,h⟩ := spin_frame_all hr i hx t hz'
  obtain ⟨D,hD,hd⟩ := rotation_size hr i t Y hY.continuousAt
  obtain ⟨U,hU,hn,hunit⟩ := Genus.spin_gap_unit hr i hx t hz' hc ht
  have hu : ContinuousAt (U ∘ ⇑(R₀)) b := hU.continuousAt.comp (R₀).continuous.continuousAt
  have hi := (hu.inv₀ hn).norm.const_mul D
  let B := D * ‖(U ((R₀) b))⁻¹‖ + 1
  have hb' : D * ‖(U ((R₀) b))⁻¹‖ < B := lt_add_one _
  refine ⟨B,by unfold B; positivity,?_⟩
  filter_upwards [hd,(R₀).continuous.continuousAt.eventually hunit,hu.eventually_ne hn,
    hi.eventually (gt_mem_nhds hb'),(R₀).continuous.continuousAt.eventually h,
    ((Y₀).chartOpen i).eventually_mem hb] with y hD' hmu hne hB' hf hy
  intro v hv hr'
  obtain ⟨h₁,h₂⟩ := Genus.spin_angular_complex hr i hy t v hv hr'
  have he := hf.2.2 _ h₁
  rw [h₂] at he
  have he' : v = realRotation hr i t Y y := by
    apply (R₀).injective
    rw [realRotation,ContinuousLinearEquiv.apply_symm_apply]
    exact he
  change U ((R₀) y) ≠ 0 at hne
  have hw : ‖(sectionAt hr t).coord i y‖ =
      ‖(U ((R₀) y))⁻¹‖ * ‖Genus.spinGap hr i t c ((R₀) y)‖ := by
    rw [hmu,← norm_mul,mul_comm ((F).density i t _),inv_mul_cancel_left₀ hne]
    rfl
  rw [he']
  apply hD'.trans
  rw [hw,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hB'.le (norm_nonneg _)

end Drop.MeasuredCut
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
