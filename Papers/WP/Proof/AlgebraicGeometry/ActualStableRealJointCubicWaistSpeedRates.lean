import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistSpeedRotation

/-! The product chart and the speed for arbitrary angular tangents of the section. -/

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
-- Invert the pair of the actual forgetful map and the two-point separation.
theorem spin_gap_inverse (hx : x ∈ U₀) (t : Fin n)
    (hz : (sectionAt hr t).coord i ((R₀).symm x) = 0)
    (hc : H₀ H c (m₀ x, 0)) (ht : H (m₀ x, 0) = (o₀(m₀ x)) ≫ (mk₀) t)
    (hs : Smooth (A (m₀ x)).prestable.projection) :
    ∃ p : OpenPartialHomeomorph V (W × ℂ), (⇑p = fun y => (m₀ y,spinGap hr i t c y)) ∧
      x ∈ p.source ∧ p x = (m₀ x, 0) ∧ AnalyticAt ℂ p x ∧
      AnalyticAt ℂ p.symm (m₀ x, 0) := by
  obtain ⟨v,hv,hw⟩ := spin_gap_vertical hr i hx t hz hc ht hs
  have hrk := (F).rank_smooth hr (atlas hr) (atlas (stable_succ hr)) i hx hs
  obtain ⟨ha,h₀⟩ := spin_gap_analytic hr i hx t hz hc ht
  have hm := (F).analytic i x hx
  obtain ⟨p,hp,hx',hi⟩ := Transverse.pair_inverse (Collision.dimension_succ hr)
    hm ha hrk v hv hw
  rw [h₀] at hi
  refine ⟨p,hp,hx',?_,?_,hi⟩
  · rw [hp]
    exact Prod.ext rfl h₀
  rw [hp]
  exact hm.prod ha

set_option maxHeartbeats 650000 in
-- The one-dimensional kernel identifies any angular tangent with the normalized frame.
theorem spin_gap_rates (hx : x ∈ U₀) (t : Fin n)
    (hz : (sectionAt hr t).coord i ((R₀).symm x) = 0)
    (hc : H₀ H c (m₀ x, 0)) (ht : H (m₀ x, 0) = (o₀(m₀ x)) ≫ (mk₀) t) :
    ∃ (L : V → ℂ) (C : ℝ), AnalyticAt ℂ L x ∧ 0 < C ∧ ∀ᶠ y in 𝓝 x, ∀ v,
      fderiv ℂ (m₀) y v = 0 →
      fderiv ℂ ((F).density i t) y v = spinRate ((F).density i t y) →
        (fderiv ℂ (c ∘ (p₀)) y v).2 =
          spinRate (spinGap hr i t c y) + spinGap hr i t c y ^ 2 * L y ∧
        ‖(fderiv ℂ (c ∘ (p₀)) y v).2 - spinRate (spinGap hr i t c y)‖ ≤
          C * ‖spinGap hr i t c y‖ ^ 2 := by
  obtain ⟨Y,hY,hd⟩ := spin_frame_all hr i hx t hz
  have hu := hd.mono fun _ h => And.intro h.1 h.2.1
  obtain ⟨L,hL,hb⟩ := spin_gap_rotation hr i hx t hz hc ht hY hu
  obtain ⟨C,hC,hb'⟩ := spin_gap_bound hr i hx t hz hc ht hY hu
  refine ⟨L,C,hL,hC,?_⟩
  filter_upwards [hd,hb,hb'] with y hy h h'
  intro v hv h₁
  rw [hy.2.2 v hv,h₁]
  exact ⟨h,h'⟩

end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
