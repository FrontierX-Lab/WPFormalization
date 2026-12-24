import Papers.WP.Proof.Geometry.NormalVolumeInjectivity.OriginalExponentialPathLift
import Mathlib.Topology.SeparatedMap

/-! Propagation of distinct original exponential preimages from a basepoint
to the actual metric ball, by genuine confined lifts. -/

noncomputable section
set_option autoImplicit false
open Function MeasureTheory Metric Set
open scoped ENNReal Manifold Topology

namespace WP.V5.Geometry.ConformalNormal.MetricConstruction

open WP.V5.MeasuredGeometry

/-- The original distance infimum supplies an actual original curve with
strictly shorter physical length than every strictly larger radius. -/
theorem exists_original_curve_of_dist_lt (X : ProperPointedMeasured) (G : ConformalRealization X)
    {p q : X} {r : ℝ} (h : dist p q < r) :
    letI := G.charts
    ∃ γ : ℝ → X, IsC1Curve G.atlas γ ∧ γ 0 = p ∧ γ 1 = q ∧
      (∫ s in (0 : ℝ)..1, curveSpeed G.weight γ s) < r := by
  let _ := G.charts
  let _ := G.analytic
  have hr : 0 < r := dist_nonneg.trans_lt h
  have hD : intrinsicEDist G.weight p q < ENNReal.ofReal r := by
    rw [← G.metric_eq]
    exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr h
  simp only [intrinsicEDist, iInf_lt_iff] at hD
  obtain ⟨γ, hγ, h0, h1, hL⟩ := hD
  rw [original_curveLength_eq_intervalIntegral G.weight hγ] at hL
  exact ⟨γ, hγ, h0, h1, (ENNReal.ofReal_lt_ofReal_iff hr).mp hL⟩

/-- Distinct preimages of the basepoint in the smaller original tangent ball
produce at least as many preimages of every actual metric-ball point in
the doubled original tangent ball. -/
theorem original_exponential_even_covering_from_preimages
    (X : ProperPointedMeasured) [CompactSpace X] (G : SmoothRealization X)
    {K r : ℝ} (hK : 0 < K) (hr : 0 < r) (hShort : Real.sqrt K * (2 * r) < Real.pi)
    (hCurv : letI := G.charts; ∀ p : X, |gaussianCurvature G.weight p| ≤ K) (p : X)
    {N : ℕ} (x : Fin N → ℂ) (hx : Injective x)
    (hRad : letI := G.charts; ∀ i, x i ∈ (tangentBall G.weight p r : Set ℂ))
    (hRoot : letI := G.charts; ∀ i, exponential G.weight p (x i) = p)
    {q : X} (hq : q ∈ ball p r) :
    letI := G.charts
    ∃ y : Fin N → ℂ, Injective y ∧
      (∀ i, y i ∈ (tangentBall G.weight p (2 * r) : Set ℂ)) ∧
      ∀ i, exponential G.weight p (y i) = q := by
  classical
  let _ := G.charts
  let _ := G.analytic
  let w := G.weight
  let E := exponential w p
  let D : Set ℂ := tangentBall w p (2 * r)
  let P (a : D) := E a
  obtain ⟨γ, hγ, h0, h1, hLength⟩ :=
    exists_original_curve_of_dist_lt X G.toConformalRealization
      (show dist p q < r by rw [dist_comm]; exact mem_ball.mp hq)
  have hLift (i : Fin N) :
      ∃ β : ℝ → ℂ, ContinuousOn β (Icc 0 1) ∧ β 0 = x i ∧ EqOn (E ∘ β) γ (Icc 0 1) ∧
        MapsTo β (Icc 0 1) D := by
    have hRadius := (mem_tangentBall_iff_physical_norm w p r (x i)).mp (hRad i)
    have hBudget : Real.sqrt (pointWeight w p) * ‖x i‖ +
        (∫ s in (0 : ℝ)..1, curveSpeed w γ s) < 2 * r := by linarith
    have hBase : E (x i) = γ 0 := (hRoot i).trans h0.symm
    obtain ⟨β, hβ, hStart, hEq, hβD, _⟩ := exists_original_exponential_path_lift w
      G.smooth G.complete_geodesics hK (by positivity) hShort hCurv p hγ hBase hBudget
    exact ⟨β, hβ, hStart, hEq, hβD⟩
  choose β hβ hStart hEq hβD using hLift
  have hP : IsLocalHomeomorph P :=
    original_exponential_on_tangentBall_isLocalHomeomorph w G.smooth G.complete_geodesics hK
      hShort hCurv p
  let J := Icc (0 : ℝ) 1
  let B (i : Fin N) (t : J) : D := ⟨β i t, hβD i t.2⟩
  have hB (i : Fin N) : Continuous (B i) :=
    ((continuousOn_iff_continuous_domRestrict.mp (hβ i))).subtype_mk
      (fun t ↦ hβD i t.2)
  have hBc (i : Fin N) : P ∘ B i = γ ∘ (Subtype.val : J → ℝ) := by
    ext t
    exact hEq i t.2
  let _ : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let o : J := ⟨0, le_rfl, zero_le_one⟩
  let u : J := ⟨1, zero_le_one, le_rfl⟩
  let y (i : Fin N) := β i 1
  refine ⟨y, ?_, fun i ↦ hβD i ⟨zero_le_one, le_rfl⟩, fun i ↦ ?_⟩
  · intro i j hij
    have he : B i u = B j u := Subtype.ext hij
    have hSame := (T2Space.isSeparatedMap P).eq_of_comp_eq hP.isLocallyInjective
      (hB i) (hB j) ((hBc i).trans (hBc j).symm) u he
    have h := congrArg (fun L : J → D ↦ (L o : ℂ)) hSame
    change β i 0 = β j 0 at h
    exact hx ((hStart i).symm.trans (h.trans (hStart j)))
  · have h := hEq i (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)
    exact h.trans h1

end WP.V5.Geometry.ConformalNormal.MetricConstruction
