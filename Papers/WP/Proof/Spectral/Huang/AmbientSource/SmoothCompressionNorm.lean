import Papers.WP.Proof.Spectral.Huang.AmbientSource.AbelKernel.SignedTrace
import Papers.WP.Proof.Spectral.Huang.AmbientSource.ActualBorelQuotientMultiplier

/-! Uniform continuous multiplier error controls the original removed
compression by the positive base trace on the same cutoff. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open WP.External WP.External.HyperbolicPacking WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Spectral WP.V5.Spectral.DetectorProof
open Set MeasureTheory Polynomial ContinuousLinearMap
open scoped CStarAlgebra

namespace WP.V5.AmbientSpectral

universe u v w
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} (A : AmbientRealization H)
  {hc : CompleteAmbient A} (B : SourceBundle A hc) (W : ClassicalWPSource B)
  (g n : ℕ) (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0)) (hn : 1 ≤ n)

local notation "Surface" => BorderedGeometry.surface (AmbientRealization.model A g n X)
local notation "E" => Lp ℂ 2 (QuotientSurface.area Surface)

set_option maxHeartbeats 1600000 in
-- The calculation uses the exact operator, spatial cutoff, and finite-area structures.
/-- The exact original positive base mass bounds every uniform quotient error.
The smooth diagonal is supplied on the same physical space and cutoff. -/
theorem actual_huang_smooth_compression_norm (b : HuangBump) (ξ : ℝ → ℝ)
    (hξ : Continuous ξ) (L : ℝ) (hL : 0 ≤ L) (Q : ℕ) (τ : ℝ)
    {ι : Type*} (basis : HilbertBasis ι ℂ E)
    (hSmooth :
      let χ := actualTruncationCutoff A B W g n hs X (truncationHeight L Q)
        (truncationHeight_ge_one L Q hL)
      let M := actualHuangBumpOperator A B W g n hs X hn b
      let c := sourceNormalizedConstant A g n X
      HasSum (fun i => inner ℂ (basis i)
        (χ ((cfc (p := IsSelfAdjoint) (fun x : ℝ => x * ξ x) M)
          ((1 - InnerProductSpace.rankOne ℂ c c) (χ (basis i)))))) (τ : ℂ)) :
    0 ≤ actualTrace A B W g n hs X b Q 1 L ∧
    ∀ (p : Polynomial ℝ) (δ : ℝ), 0 ≤ δ →
      (∀ x ∈ Icc 0 (huangMultiplierA b), |p.eval x - ξ x| ≤ δ) →
      |τ - actualRemovedTrace A B W g n hs X b Q p L| ≤
        δ * actualTrace A B W g n hs X b Q 1 L := by
  let Y := truncationHeight L Q
  let hY := truncationHeight_ge_one L Q hL
  let χ := actualTruncationCutoff A B W g n hs X Y hY
  let R := actualHuangBumpSqrt A B W g n hs X hn b
  let S := R.comp χ
  let M := actualHuangBumpOperator A B W g n hs X hn b
  let c := sourceNormalizedConstant A g n X
  let Z : E →L[ℂ] E := 1 - InnerProductSpace.rankOne ℂ c c
  let T := cfc (p := IsSelfAdjoint) (fun x : ℝ => x * ξ x) M
  have hProps := actualHuangBumpOperator_positive A B W g n hs X hn b
  obtain ⟨hSelf, hNonneg, hLe, hR, _⟩ := hProps
  have hRange : spectrum ℝ M ⊆ Icc 0 (huangMultiplierA b) := fun x hx =>
    ⟨(StarOrderedRing.nonneg_iff_spectrum_nonneg (R := ℝ) M hSelf).mp hNonneg x hx,
      (le_algebraMap_iff_spectrum_le hSelf).mp hLe x hx⟩
  have hχ := actualTruncationCutoff_selfAdjoint A B W g n hs X Y hY
  have hRZ : R.comp Z = Z.comp R :=
    actualHuangBumpSqrt_commutes_constantComplement A B W g n hs X b hn
  have hMass := actual_huang_cutoff_square_mass_hasSum A B W g n hs X hn b L Q hY basis
    (actualHuangPolynomial_hasSum_signed_full_diagonal A B W g n hs X hn b 1 L Q hL basis)
  have hMass' : HasSum (fun i => ‖S (basis i)‖ ^ 2) (actualTrace A B W g n hs X b Q 1 L) := hMass
  refine ⟨hMass'.tsum_eq ▸ tsum_nonneg (fun _ => sq_nonneg _), ?_⟩
  intro p δ hδ hErr
  let η : ℝ → ℝ := fun x => p.eval x - ξ x
  let V := cfc (p := IsSelfAdjoint) η M
  have hη : Continuous η := p.continuous.sub hξ
  have hV : ‖V‖ ≤ δ := norm_cfc_le hδ (fun x hx => by
    simpa only [Real.norm_eq_abs] using hErr x (hRange hx))
  have hDiff : actualHuangPolynomial A B W g n hs X hn b p - T = R * (V * R) := by
    let q : ℝ → ℝ := fun x => (Polynomial.X * p).eval x
    let ψ : ℝ → ℝ := fun x => x * ξ x
    have hQ : aeval M (Polynomial.X * p) = cfc (p := IsSelfAdjoint) q M :=
      (cfc_polynomial (Polynomial.X * p) M hSelf).symm
    have hSub : cfc (p := IsSelfAdjoint) q M - cfc (p := IsSelfAdjoint) ψ M =
        cfc (p := IsSelfAdjoint) (fun x => q x - ψ x) M :=
      (cfc_sub q ψ M (Polynomial.X * p).continuous.continuousOn
        (continuous_id.mul hξ).continuousOn).symm
    change aeval M (Polynomial.X * p) - cfc (p := IsSelfAdjoint) ψ M = R * (cfc η M * R)
    rw [hQ, hSub,
      show R = cfc (p := IsSelfAdjoint) Real.sqrt M from
        actualHuangBumpSqrt_eq_cfc A B W g n hs X b hn,
      ← cfc_mul η Real.sqrt M hη.continuousOn Real.continuous_sqrt.continuousOn,
      ← cfc_mul Real.sqrt (fun x => η x * Real.sqrt x) M Real.continuous_sqrt.continuousOn
        (hη.mul Real.continuous_sqrt).continuousOn]
    apply cfc_congr
    intro x hx
    dsimp only [q, ψ]
    simp only [eval_mul, eval_X, ← mul_sub]
    change x * η x = Real.sqrt x * (η x * Real.sqrt x)
    calc
      _ = (Real.sqrt x * Real.sqrt x) * η x := by rw [Real.mul_self_sqrt (hRange hx).1]
      _ = _ := by ring
  let f := fun i => inner ℂ (basis i) (S.adjoint (V (Z (S (basis i)))))
  have hBound := (actual_truncation_bounded_removed_multiplier_diagonal A B W g n hs X
    b L Q basis R V hY hMass'.summable hMass'.tsum_eq δ hV).2.2
  change |(∑' i, f i).re| ≤ _ at hBound
  have hP := actual_huang_removed_polynomial_diagonal A B W g n hs X hn b L Q p hL hY basis
    (actualHuangPolynomial_hasSum_signed_full_diagonal A B W g n hs X hn b p L Q hL basis)
  have hSum : HasSum f ((actualRemovedTrace A B W g n hs X b Q p L - τ : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub]
    convert hP.sub hSmooth using 1
    funext i
    dsimp only [f]
    have hPoint : S.adjoint (V (Z (S (basis i)))) =
        χ ((actualHuangPolynomial A B W g n hs X hn b p - T) (Z (χ (basis i)))) := by
      rw [hDiff]
      have hχa : χ.adjoint = χ := hχ.adjoint_eq
      have hRa : R.adjoint = R := hR.adjoint_eq
      simp only [S, adjoint_comp, hχa, hRa, comp_apply, mul_apply_eq_comp]
      have hZ : Z (R (χ (basis i))) = R (Z (χ (basis i))) :=
        (congrArg (fun L : E →L[ℂ] E => L (χ (basis i))) hRZ).symm
      rw [hZ]
    rw [hPoint, sub_apply, map_sub, inner_sub_right]
  rw [hSum.tsum_eq, Complex.ofReal_re, abs_sub_comm] at hBound
  exact hBound

end WP.V5.AmbientSpectral
