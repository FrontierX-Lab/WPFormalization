import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistSpeedRates

/-! Uniform normalization in the real tangent coordinates of the original WP pairing. -/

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

variable {H : Model (WP.dimension g n) × ℂ →
      Point ((domains hr).family ((forget hr).onIndex i)).family.prestable.curve}
    {c : Point ((domains hr).family ((forget hr).onIndex i)).family.prestable.curve →
      Model (WP.dimension g n) × ℂ}

local notation "V₀" => RealModel (WP.dimension g (n + 1))

theorem spin_angular_complex {y : V₀} (hy : (R₀) y ∈ U₀) (t : Fin n) (v : V₀)
    (hv : fderiv ℝ ((F).chartMap i) y v = 0)
    (hd : fderiv ℝ ((sectionAt hr t).coord i) y v = spinRate ((sectionAt hr t).coord i y)) :
    fderiv ℂ (m₀) ((R₀) y) ((R₀) v) = 0 ∧
    fderiv ℂ ((F).density i t) ((R₀) y) ((R₀) v) = spinRate ((F).density i t ((R₀) y)) := by
  have ha := (((F).analytic i _ hy).differentiableAt.hasFDerivAt.restrictScalars ℝ).comp y
    (R₀).hasFDerivAt
  have hb := (complexify (WP.dimension g n)).symm.hasFDerivAt.comp y ha
  have he := (((F).analytic_density i t _ hy).differentiableAt.hasFDerivAt.restrictScalars
    ℝ).comp y (R₀).hasFDerivAt
  constructor
  · rw [Projection.chartMap,hb.fderiv] at hv
    apply (complexify (WP.dimension g n)).symm.injective
    rw [map_zero]
    exact hv
  change fderiv ℝ ((F).density i t ∘ ⇑(R₀)) y v = _ at hd
  rw [he.fderiv] at hd
  exact hd

set_option maxHeartbeats 650000 in
-- Pull both estimates back to the real chart, for all vectors with the prescribed angle.
theorem spin_gap_real {x : V₀} (hx : (R₀) x ∈ U₀) (t : Fin n)
    (hz : (sectionAt hr t).coord i x = 0)
    (hc : H₀ H c (m₀ ((R₀) x), 0)) (ht : H (m₀ ((R₀) x), 0) = (o₀(m₀ ((R₀) x))) ≫ (mk₀) t) :
    ∃ (L : V → ℂ) (C : ℝ), AnalyticAt ℂ L ((R₀) x) ∧ 0 < C ∧ ∀ᶠ y in 𝓝 x, ∀ v,
      fderiv ℝ ((F).chartMap i) y v = 0 →
      fderiv ℝ ((sectionAt hr t).coord i) y v = spinRate ((sectionAt hr t).coord i y) →
        let u := (R₀) v
        let z := (R₀) y
        let Δ := spinGap hr i t c z
        fderiv ℂ (m₀) z u = 0 ∧
        (fderiv ℂ (c ∘ (p₀)) z u).2 = spinRate Δ + Δ ^ 2 * L z ∧
        ‖(fderiv ℂ (c ∘ (p₀)) z u).2 - spinRate Δ‖ ≤ C * ‖Δ‖ ^ 2 := by
  have hz' : (sectionAt hr t).coord i ((R₀).symm ((R₀) x)) = 0 := by simpa using hz
  obtain ⟨L,C,hL,hC,h⟩ := spin_gap_rates hr i hx t hz' hc ht
  refine ⟨L,C,hL,hC,?_⟩
  have hu := (Q i).coordinates.isOpen.eventually_mem hx
  filter_upwards [(R₀).continuous.continuousAt.eventually (hu.and h)] with y hy
  intro v hv hd
  obtain ⟨h₁,h₂⟩ := spin_angular_complex hr i hy.1 t v hv hd
  exact ⟨h₁,hy.2 _ h₁ h₂⟩

end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
