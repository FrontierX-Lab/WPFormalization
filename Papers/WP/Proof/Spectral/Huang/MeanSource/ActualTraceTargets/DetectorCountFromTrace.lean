import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualTraceTargets.DetectorPhysicalModes
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualTraceTargets.DetectorRetainedLower
import Papers.WP.Proof.Spectral.Huang.AmbientSource.FiniteSpectrumDiagonal
import Papers.WP.Proof.Spectral.Huang.AmbientSource.PositiveCompression
import Papers.WP.Proof.Spectral.Huang.Detector.AreaBounds

/-! The original pointwise (J.27) from the ordinary full physical
Hilbert diagonal of (J.6). The actual detector, retained weights and
constant removal are all obtained on that same surface. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z

namespace WP.V5.Spectral.ActualTraceReview

open WP.External WP.External.HyperbolicPacking WP.V5.Local.WPSource WP.V5.Local.Joint
open WP.V5.Spectral WP.V5.Spectral.CriticalMeanProof WP.V5.Spectral.DetectorProof
open WP.V5.AmbientSpectral
open Set Finset Polynomial MeasureTheory

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : HuangCarrierGeometry G H)
  (B : SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
  (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S)

include R in
/-- Pointwise count bound (J.27), obtained from the actual full-trace
diagonal already needed in J.6. All counted cuspidal and residual
multiplicities contribute before the constant mode is removed. -/
theorem actual_j27_count_from_full_diagonal
    (g n Q : ℕ) (hs : WP.Stable g n) (hn : 1 ≤ n) (X : G.Moduli g n (fun _ => 0))
    (b : HuangBump) (L ε : ℝ) (hL : 1 ≤ L) (hε : 0 < ε) (hεq : ε < 1/4)
    (hDegree : detectorDegreeThreshold b L ε ≤ Q)
    {ι : Type z}
    (basis : HilbertBasis ι ℂ (Lp ℂ 2 (A.ambient.model g n X).surface.area))
    (hFull :
      let hY := truncationHeight_ge_one L Q (zero_le_one.trans hL)
      let χ := actualTruncationCutoff A.ambient B W g n hs X (truncationHeight L Q) hY
      let p := detectorQuotient (huangMultiplierA b) (detectorTheta b ε) Q
      let T := actualHuangPolynomial A.ambient B W g n hs X hn b p
      HasSum (fun i => inner ℂ (basis i) (χ (T (χ (basis i)))))
        ((DetectorProof.actualTrace A B W g n hs X b Q p L : ℝ) : ℂ)) :
    (huangPositiveCount S X (1/4-ε) : ℝ) ≤
      4*DetectorProof.actualRemovedTrace A B W g n hs X b Q
        (detectorQuotient (huangMultiplierA b) (detectorTheta b ε) Q) L := by
  classical
  let hY := truncationHeight_ge_one L Q (zero_le_one.trans hL)
  let E := Lp ℂ 2 (A.ambient.model g n X).surface.area
  let c := sourceNormalizedConstant A.ambient g n X
  let Z : E →L[ℂ] E := 1-InnerProductSpace.rankOne ℂ c c
  let χ := actualTruncationCutoff A.ambient B W g n hs X (truncationHeight L Q) hY
  let p := detectorQuotient (huangMultiplierA b) (detectorTheta b ε) Q
  let d := detectorPolynomial (huangMultiplierA b) (detectorTheta b ε) Q
  let T := actualHuangPolynomial A.ambient B W g n hs X hn b p
  let τ := DetectorProof.actualRemovedTrace A B W g n hs X b Q p L
  have hQ : 1 ≤ Q := by
    have h₂ : 2 ≤ detectorWindowDegree b ε := le_max_left _ _
    have hW : detectorWindowDegree b ε ≤ detectorDegreeThreshold b L ε := le_max_left _ _
    omega
  obtain ⟨_,_,_,_,hFamily⟩ := actual_j12_detector_scalar_family b ε L hε hεq hL
  obtain ⟨_,_,_,hPoly,hPositive,_⟩ := hFamily Q hQ
  change Polynomial.X*p = d at hPoly
  have hSqrtPos : ∀ x ∈ Set.Icc 0 (huangMultiplierA b), 0 ≤ (Polynomial.X*p).eval x := by
    intro x hx
    rw [hPoly]
    exact (hPositive x hx).1
  obtain ⟨U,hU,hSquare,hEigen⟩ :=
    actual_huang_polynomial_sqrt A.ambient B W g n hs X hn b p hSqrtPos
  have hSelf : IsSelfAdjoint T := by
    change IsSelfAdjoint (actualHuangPolynomial A.ambient B W g n hs X hn b p)
    rw [← hSquare]
    apply ContinuousLinearMap.isSelfAdjoint_iff'.mpr
    change (U.comp U).adjoint = U.comp U
    rw [ContinuousLinearMap.adjoint_comp,hU.adjoint_eq]
  have hχ := actualTruncationCutoff_selfAdjoint A.ambient B W g n hs X (truncationHeight L Q) hY
  have hZ : IsSelfAdjoint Z := constant_complement_selfAdjoint c
  have hc := sourceNormalizedConstant_norm A.ambient B g n X hs
  have hTc := actualHuangPolynomial_constant A.ambient B W g n hs X hn b p
  have hRaw := actual_huang_removed_polynomial_diagonal A.ambient B W g n hs X hn
    b L Q p (zero_le_one.trans hL) hY basis hFull
  have hNormSum : HasSum (fun i => ‖U (Z (χ (basis i)))‖^2) τ := by
    have hId (i : ι) :
        (inner ℂ (basis i) (χ (T (Z (χ (basis i)))))).re = ‖U (Z (χ (basis i)))‖^2 := by
      have hC := selfAdjoint_inner_constant_complement T hSelf c (χ (basis i)) hc
        (((Polynomial.X*p).eval (huangMultiplierA b) : ℝ) : ℂ) hTc
      change inner ℂ (χ (basis i)) (T (Z (χ (basis i)))) =
        inner ℂ (Z (χ (basis i))) (T (Z (χ (basis i)))) at hC
      rw [← ContinuousLinearMap.adjoint_inner_left χ,hχ.adjoint_eq,hC]
      change (inner ℂ (Z (χ (basis i)))
        (actualHuangPolynomial A.ambient B W g n hs X hn b p (Z (χ (basis i))))).re = _
      rw [← hSquare]
      change (inner ℂ (Z (χ (basis i))) (U (U (Z (χ (basis i)))))).re = _
      rw [← ContinuousLinearMap.adjoint_inner_left U,hU.adjoint_eq,inner_self_eq_norm_sq_to_K]
      norm_cast
    change HasSum (fun i => inner ℂ (basis i) (χ (T (Z (χ (basis i)))))) (τ:ℂ) at hRaw
    simpa only [hId,Complex.ofReal_re] using Complex.hasSum_re hRaw
  let t := (1:ℝ)/4-ε
  let J := {j : ℕ | ∃ e : ℝ, S.positiveEigenvalue X j = some e ∧ e ≤ t}
  let hFinite : J.Finite := R.finite_below g n X t (sub_lt_self _ hε)
  let : Fintype J := hFinite.fintype
  let ell : J → ℝ := fun j => j.property.choose
  have he (j : J) : S.positiveEigenvalue X j.val = some (ell j) := j.property.choose_spec.1
  have ht (j : J) : ell j ≤ t := j.property.choose_spec.2
  have hBelow (j : J) : ell j < 1/4 := (ht j).trans_lt (sub_lt_self _ hε)
  let v : J → E := fun j => listedActualDetectorMode A S R g n X j.val (ell j) (he j)
  have hv : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [show inner ℂ (v i) (v j) =
        inner ℂ (listedActualDetectorMode A S R g n X i.val (ell i) (he i))
          (listedActualDetectorMode A S R g n X j.val (ell j) (he j)) from rfl,
      listedActualDetectorMode_inner]
    simp only [Subtype.val_inj]
  have hFixed (j : J) : Z (v j) = v j := by
    have h := listedActualDetectorMode_constant_orthogonal A S R g n X j.val (ell j) (he j)
    change inner ℂ c (v j) = 0 at h
    change v j - inner ℂ c (v j) • c = v j
    rw [h,zero_smul,sub_zero]
  let weight : J → ℝ := fun j => (Polynomial.X*p).eval (exceptionalMultiplier b (ell j))
  let massTerm := fun j => exceptionalTerm S b X d.eval j * CriticalMeanProof.retainedMass A B W S R g n hs X L Q j
  have hTerm (j : J) : massTerm j.val = weight j*‖χ (v j)‖^2 := by
    have hNorm := listedActualDetectorMode_cutoff_norm A B W S R g n hs X L Q hY j.val (ell j) (he j)
    change ‖χ (v j)‖^2 = _ at hNorm
    rw [hNorm]
    simp only [massTerm,exceptionalTerm,he,ite_eq_left
      (show 0<ell j ∧ ell j<1/4 from ⟨S.positive X j.val (ell j) (he j),hBelow j⟩),weight,hPoly]
  have hw (j : J) : 0 < weight j := by
    have hEach := original_detector_retained_eigenmode_lower A B W S R g n Q hs hn X b L ε
      hL hε hεq hDegree j.val (ell j) (he j) (ht j)
    change (1:ℝ)/4 ≤ massTerm j.val at hEach
    rw [hTerm] at hEach
    by_contra! h
    have hNonpos := mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg ‖χ (v j)‖)
    linarith only [hEach,hNonpos]
  have hModal (j : J) : U (v j) = (Real.sqrt (weight j) : ℂ) • v j :=
    hEigen (v j) (exceptionalMultiplier b (ell j))
      (listedActualDetectorMode_eigen A B W S R g n hs X hn b j.val (ell j) (he j) (hBelow j)) (hw j)
  have hComparison := finite_retained_spectrum_le_positive_diagonal basis χ Z U hχ hZ hU v hv
    weight (fun j => (hw j).le) hFixed hModal τ hNormSum
  have hEntry := original_detector_retained_sum_lower A B W S R g n Q hs hn X b L ε hL hε hεq hDegree
  change (huangPositiveCount S X t : ℝ) ≤ 4*∑ j ∈ hFinite.toFinset, massTerm j at hEntry
  change (huangPositiveCount S X t : ℝ) ≤ 4*τ
  calc
    _ ≤ 4*∑ j ∈ hFinite.toFinset, massTerm j := hEntry
    _ = 4*∑ j : J, weight j*‖χ (v j)‖^2 := by
      rw [Finset.sum_subtype hFinite.toFinset (fun x => Set.Finite.mem_toFinset hFinite) massTerm]
      congr 1
      exact Finset.sum_congr rfl (fun j _ => hTerm j)
    _ ≤ _ := mul_le_mul_of_nonneg_left hComparison (by norm_num)

end WP.V5.Spectral.ActualTraceReview
