import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakCrossed

/-! Stokes on a strip of regular levels for any closed horizontal pair. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Metric Set ContinuousAlternatingMap
open scoped Topology ContDiff Convolution
open WP.Geometry.Cohomology WP.External
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak

open ComplexEtale Surface.Degree
variable {d k l : ℕ}
local notation "E" => RealModel d
local notation "W" => actualRealContinuousWedge


variable {I J : Type} {N : ℕ}

def boundaryFlux (Q B : Alt d 2) (θ : Alt d 1) (ζ : E →L[ℝ] ℝ) :=
  flux Q (B - Q) θ ζ

theorem boundary_add (Q B : Alt d 2) (θ : Alt d 1) (ζ ξ : E →L[ℝ] ℝ) :
    boundaryFlux Q B θ (ζ + ξ) = boundaryFlux Q B θ ζ + boundaryFlux Q B θ ξ := by
  cases d with
  | zero => exact (zero_add _).symm
  | succ j =>
    let t := transgress Q (B - Q) θ j
    have he : (ζ + ξ).smulRight t = ζ.smulRight t + ξ.smulRight t := by
      ext v w
      simp [add_smul]
    unfold boundaryFlux
    rw [flux_succ, flux_succ, flux_succ, realModelOneWedge, realModelOneWedge,
      realModelOneWedge, ← alternatizeUncurryFinCLM_apply, he,
      ← alternatizeUncurryFinCLM_apply, ← alternatizeUncurryFinCLM_apply, _root_.map_add,
      ContinuousAlternatingMap.add_apply, add_div]

theorem horizontal_mass (C : OpenSmoothChartArrows I J E) (U : TracePartition C N)
    (hu : U.Exchange U) (M : I → Set E)
    (he : ∀ e x, x ∈ C.overlap e → (x ∈ M (C.source e) ↔ C.arrow e x ∈ M (C.target e)))
    (Q : I → E → Alt d 2) (η : I → E → Alt d 1) (A : I → E → Alt d 2)
    (T : I → E → Alt d 2)
    (ho : ∀ i, IsOpen (M i))
    (hd : ∀ i, ∀ x ∈ M i, ∃ τ, τ ≠ 0 ∧
      (∀ v, Q i x ![τ, v] = 0) ∧ (∀ v, A i x ![τ, v] = 0) ∧
      (∀ v, T i x ![τ, v] = 0))
    (hq : ∀ i, ∀ x ∈ M i, Differentials (Q i) 0 x)
    (ha : ∀ i, ∀ x ∈ M i, Differentials (A i) 0 x)
    (ht : ∀ i, ∀ x ∈ M i, Differentials (η i) (T i) x)
    (hQ : CompatibleOn C M Q) (hη : CompatibleOn C M η) (hA : CompatibleOn C M A)
    (χ : I → E → ℝ)
    (hχ : ∀ i, ∀ x ∈ M i, ContDiffAt ℝ 1 (χ i) x)
    (hz : ∀ i, ∀ x ∈ C.chart i, x ∉ M i → χ i =ᶠ[𝓝 x] 0)
    (hI : ∀ e x, x ∈ C.overlap e → x ∈ M (C.source e) →
      χ (C.source e) x = χ (C.target e) (C.arrow e x)) :
    (∀ k, Integrable (fun y => U.weight k y *
      boundaryFlux (Q (U.chart k) y) (A (U.chart k) y) (η (U.chart k) y)
        (fderiv ℝ (χ (U.chart k)) y))) ∧
    (∑ k, ∫ y, U.weight k y *
      boundaryFlux (Q (U.chart k) y) (A (U.chart k) y) (η (U.chart k) y)
        (fderiv ℝ (χ (U.chart k)) y)) = 0 := by
  cases d with
  | zero =>
    have h (Q B : Alt 0 2) (θ : Alt 0 1) (ζ : RealModel 0 →L[ℝ] ℝ) :
        boundaryFlux Q B θ ζ = 0 := rfl
    simp only [h, mul_zero, integral_zero, Finset.sum_const_zero]
    exact ⟨fun _ => integrable_zero _ _ _, trivial⟩
  | succ j =>
    let P := fun i x => transgress (Q i x) (A i x - Q i x) (η i x) j
    let D := fun i x => χ i x • P i x
    let B := fun i => tested (χ i) (P i) 0
    have ht (i) (x) (hx : x ∈ C.chart i) : Differentials (D i) (B i) x := by
      by_cases hs : x ∈ M i
      · have hc : Differentials (P i) 0 x := by
          refine ((hq i x hs).crossed (ha i x hs) (ht i x hs) j).congr EventuallyEq.rfl ?_
          filter_upwards [(ho i).eventually_mem hs] with y hy
          obtain ⟨τ, hn, h₁, h₂, h₃⟩ := hd i y hy
          exact (crossed_zero _ _ _ hn h₁ h₂ h₃).symm
        exact hc.smul (hχ i x hs)
      apply Differentials.zero.congr
      · filter_upwards [hz i x hx hs] with y hy
        simp only [D, hy, Pi.zero_apply, zero_smul]
      filter_upwards [(hz i x hx hs).eventually_nhds] with y hy
      exact tested_off (notMem_tsupport_iff_eventuallyEq.mpr hy)
    have hp : Compatible C D := by
      intro e x hx
      unfold D P
      by_cases hs : x ∈ M (C.source e)
      · rw [hI e x hx hs, hQ e x hx hs, hη e x hx hs, hA e x hx hs]
        have hc {L : RealModel (j + 1) →L[ℝ] RealModel (j + 1)}
            {R S : Alt (j + 1) 2} :
            R.compContinuousLinearMap L - S.compContinuousLinearMap L =
              (R - S).compContinuousLinearMap L := rfl
        rw [hc, transgress_pullback]
        rfl
      rw [(hz _ _ (C.overlapSub e hx) hs).self_of_nhds,
        (hz _ _ (C.mapsTo e hx) (mt (he e x hx).mpr hs)).self_of_nhds,
        Pi.zero_apply, Pi.zero_apply, zero_smul, zero_smul]
      rfl
    have heq (k) (y) : U.weight k y *
        boundaryFlux (Q (U.chart k) y) (A (U.chart k) y) (η (U.chart k) y)
        (fderiv ℝ (χ (U.chart k)) y) =
        U.weight k y * B (U.chart k) y (Pi.basisFun ℝ (Fin (2 * j + 1 + 1))) /
          (j + 1).factorial := by
      rw [mul_div_assoc, boundaryFlux, flux_succ]
      simp only [B, tested, Pi.zero_apply, smul_zero, add_zero, P]
    simp only [heq]
    constructor
    · intro k
      have hT : Test (d := j + 1) (U.weight k) (C.chart (U.chart k)) :=
        ⟨U.smooth k, U.compact k, U.inside k⟩
      exact (weighted_alt hT (fun _ hy => (ht _ _ hy).2.1)
        (Pi.basisFun ℝ (Fin (2 * j + 1 + 1)))).div_const _
    simp only [integral_div, ← Finset.sum_div, stokes C D B ht hp U hu, zero_div]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
