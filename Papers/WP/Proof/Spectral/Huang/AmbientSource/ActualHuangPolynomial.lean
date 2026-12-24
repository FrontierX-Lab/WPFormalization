import Papers.WP.Proof.Spectral.Huang.AmbientSource.ActualContinuousMultiplier
import Papers.WP.Proof.Spectral.Huang.AmbientSource.BoundedCompression
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualCorrection.MovingTests
import Papers.WP.Proof.Spectral.Huang.AmbientSource.PositiveCompression
import Papers.WP.Proof.Spectral.Huang.AmbientSource.TraceClassSandwich
import Papers.WP.Proof.Spectral.Huang.Polynomial.HuangPolynomialNorm
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Algebra.Polynomial.Smeval

/-! J.6 for the exact existing bump and polynomial normalization in the
geometric trace. The polynomial constant eigenvalue is now proved. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w

namespace WP.V5.AmbientSpectral

open WP.External WP.External.HyperbolicPacking WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Spectral WP.V5.Spectral.DetectorProof WP.V5.Spectral.ActualMeanCorrection
open WP.V5.Spectral.HuangContinuous
open MeasureTheory Polynomial
open scoped CStarAlgebra

private theorem polynomial_apply_eigen
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (M : E →L[ℂ] E) (c : E) (a : ℝ) (hM : M c = (a : ℂ) • c) (p : Polynomial ℝ) :
    aeval M p c = ((p.eval a : ℝ) : ℂ) • c := by
  have hPow (n : ℕ) : (M^n) c = ((a^n:ℝ):ℂ) • c := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',mul_apply_eq_comp,ih,map_smul,hM,smul_smul,
        pow_succ',Complex.ofReal_mul,mul_comm]
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add,add_apply,hp,hq,eval_add,Complex.ofReal_add,add_smul]
  | monomial d z =>
    rw [aeval_monomial,eval_monomial,
      mul_apply_eq_comp,hPow,ContinuousLinearMap.algebraMap_apply]
    change (z : ℂ) • (((a^d:ℝ):ℂ) • c) = ((z*a^d:ℝ):ℂ) • c
    rw [smul_smul,Complex.ofReal_mul]

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  {hc : CompleteAmbient A} (B : SourceBundle A hc) (W : ClassicalWPSource B)
  (g n : ℕ) (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0)) (hn : 1 ≤ n)

local notation "SourceArea" => QuotientSurface.area (BorderedGeometry.surface (AmbientRealization.model A g n X))

/-- The physical operator for the same fixed bump as `actualTrace`. -/
def actualHuangBumpOperator (b : HuangBump) : Lp ℂ 2 SourceArea →L[ℂ] Lp ℂ 2 SourceArea :=
  actualHuangContinuousOperator A B W g n hs X hn (traceMovingMultiplier b)

def actualHuangBumpSqrt (b : HuangBump) : Lp ℂ 2 SourceArea →L[ℂ] Lp ℂ 2 SourceArea :=
  actualHuangContinuousSqrt A B W g n hs X hn (traceMovingMultiplier b)

theorem actualHuangBumpOperator_positive (b : HuangBump) :
    let M := actualHuangBumpOperator A B W g n hs X hn b
    let R := actualHuangBumpSqrt A B W g n hs X hn b
    IsSelfAdjoint M ∧ 0 ≤ M ∧ M ≤ algebraMap ℝ (Lp ℂ 2 SourceArea →L[ℂ] Lp ℂ 2 SourceArea)
      (huangMultiplierA b) ∧ IsSelfAdjoint R ∧ R * R = M := by
  simpa only [actualHuangBumpOperator,actualHuangBumpSqrt,trace_moving_multiplier_endpoint] using
    actualHuangContinuousOperator_positive A B W g n hs X hn (traceMovingMultiplier b)

/-- The scalar in the physical full polynomial compression is exactly
the polynomial used by the geometric trace. Here `p` is the quotient
of the printed polynomial by its vanishing factor X. -/
def actualHuangPolynomial (b : HuangBump) (p : Polynomial ℝ) :
    Lp ℂ 2 SourceArea →L[ℂ] Lp ℂ 2 SourceArea :=
  aeval (actualHuangBumpOperator A B W g n hs X hn b) (Polynomial.X * p)

theorem actualHuangPolynomial_constant (b : HuangBump) (p : Polynomial ℝ) :
    actualHuangPolynomial A B W g n hs X hn b p (sourceNormalizedConstant A g n X) =
      (((Polynomial.X * p).eval (huangMultiplierA b) : ℝ) : ℂ) • sourceNormalizedConstant A g n X := by
  unfold actualHuangPolynomial
  apply polynomial_apply_eigen
  simpa only [actualHuangBumpOperator,trace_moving_multiplier_endpoint] using
    actualHuangContinuousOperator_constant A B W g n hs X hn (traceMovingMultiplier b)

/-- A nonnegative polynomial on the printed multiplier interval has its
literal positive square root on the same closed Laplacian. It acts by the
square roots of the exact positive polynomial values on its counted modes. -/
theorem actual_huang_polynomial_sqrt (b : HuangBump) (p : Polynomial ℝ)
    (hp : ∀ x ∈ Set.Icc 0 (huangMultiplierA b), 0 ≤ (Polynomial.X*p).eval x) :
    let M := actualHuangBumpOperator A B W g n hs X hn b
    ∃ U : Lp ℂ 2 SourceArea →L[ℂ] Lp ℂ 2 SourceArea,
      IsSelfAdjoint U ∧ U*U = actualHuangPolynomial A B W g n hs X hn b p ∧
      ∀ (v : Lp ℂ 2 SourceArea) (x : ℝ),
        M v = (x:ℂ) • v → 0 < (Polynomial.X*p).eval x →
        U v = (Real.sqrt ((Polynomial.X*p).eval x) : ℂ) • v := by
  dsimp only
  let M := actualHuangBumpOperator A B W g n hs X hn b
  let f := fun x : ℝ => (Polynomial.X*p).eval x
  let q := Real.sqrt ∘ f
  obtain ⟨hSelf,hNonneg,hLe,_,_⟩ := actualHuangBumpOperator_positive A B W g n hs X hn b
  have hRange : spectrum ℝ M ⊆ Set.Icc 0 (huangMultiplierA b) := fun x hx =>
    ⟨(StarOrderedRing.nonneg_iff_spectrum_nonneg (R := ℝ) M hSelf).mp hNonneg x hx,
      (le_algebraMap_iff_spectrum_le hSelf).mp hLe x hx⟩
  have hf : Continuous f := (Polynomial.X*p).continuous
  have hq : Continuous q := Real.continuous_sqrt.comp hf
  refine ⟨cfc (p := IsSelfAdjoint) q M,cfc_predicate q M,?_,?_⟩
  · change cfc q M * cfc q M = aeval M (Polynomial.X*p)
    rw [← cfc_polynomial (Polynomial.X*p) M hSelf,
      ← cfc_mul q q M hq.continuousOn hq.continuousOn]
    apply cfc_congr
    intro x hx
    exact Real.mul_self_sqrt (hp x (hRange hx))
  · intro v x hv hx
    exact selfAdjoint_cfc_apply_eigen M hSelf v x hv q hq
      ((Real.hasDerivAt_sqrt hx.ne').differentiableAt.comp x (Polynomial.X*p).differentiable.differentiableAt)

/-- The exact operator factorization (5.29) on the common actual cutoff.
The square-root operator and the quotient polynomial are computed from the
same closed Laplacian and original bump. -/
theorem actual_huang_polynomial_sandwich (b : HuangBump) (p : Polynomial ℝ)
    (Y : ℝ) (hY : 1 ≤ Y) :
    let χ := actualTruncationCutoff A B W g n hs X Y hY
    let R := actualHuangBumpSqrt A B W g n hs X hn b
    let T := R.comp χ
    let M := actualHuangBumpOperator A B W g n hs X hn b
    χ.comp ((actualHuangPolynomial A B W g n hs X hn b p).comp χ) =
      T.adjoint.comp ((aeval M p).comp T) := by
  dsimp only
  let χ := actualTruncationCutoff A B W g n hs X Y hY
  let R := actualHuangBumpSqrt A B W g n hs X hn b
  let M := actualHuangBumpOperator A B W g n hs X hn b
  let V := aeval M p
  have hProps := actualHuangBumpOperator_positive A B W g n hs X hn b
  have hR : IsSelfAdjoint R := hProps.2.2.2.1
  have hRR : R * R = M := hProps.2.2.2.2
  have hχ : IsSelfAdjoint χ := actualTruncationCutoff_selfAdjoint A B W g n hs X Y hY
  have hCommute : Commute R M := by
    rw [←hRR,←pow_two]
    exact Commute.self_pow R 2
  have hRV : Commute R V := by
    have h := Polynomial.smeval_commute ℝ (Polynomial.X : Polynomial ℝ) p hCommute
    simpa only [← Polynomial.aeval_eq_smeval,Polynomial.aeval_X] using h
  have hFactor : actualHuangPolynomial A B W g n hs X hn b p = R * (V*R) := by
    unfold actualHuangPolynomial
    rw [map_mul,Polynomial.aeval_X]
    change M*V = R*(V*R)
    rw [←hRR,mul_assoc,hRV.eq]
  change χ.comp ((actualHuangPolynomial A B W g n hs X hn b p).comp χ) =
    (R.comp χ).adjoint.comp (V.comp (R.comp χ))
  rw [hFactor,ContinuousLinearMap.adjoint_comp,hχ.adjoint_eq,hR.adjoint_eq]
  simp only [←ContinuousLinearMap.mul_def,mul_assoc]

theorem actual_huang_removed_polynomial_diagonal (b : HuangBump) (L : ℝ) (Q : ℕ)
    (p : Polynomial ℝ) (hL : 0 ≤ L) (hY : 1 ≤ truncationHeight L Q) {ι : Type*}
    (basis : HilbertBasis ι ℂ (Lp ℂ 2 SourceArea))
    (hFull : let χ := actualTruncationCutoff A B W g n hs X (truncationHeight L Q) hY
      let T := actualHuangPolynomial A B W g n hs X hn b p
      HasSum (fun i => inner ℂ (basis i) (χ (T (χ (basis i)))))
        ((actualTrace A B W g n hs X b Q p L : ℝ) : ℂ)) :
    let χ := actualTruncationCutoff A B W g n hs X (truncationHeight L Q) hY
    let c := sourceNormalizedConstant A g n X
    let T := actualHuangPolynomial A B W g n hs X hn b p
    HasSum (fun i => inner ℂ (basis i)
      (χ (T ((1 - InnerProductSpace.rankOne ℂ c c) (χ (basis i))))))
      ((actualRemovedTrace A B W g n hs X b Q p L : ℝ) : ℂ) :=
  actual_removed_trace_diagonal_of_full A B W g n hs X b L Q p hL hY basis
    (actualHuangPolynomial A B W g n hs X hn b p)
    (actualHuangPolynomial_constant A B W g n hs X hn b p) hFull

/-- The two same-surface traces in J.6 are nonnegative whenever the
original polynomial is nonnegative on the actual multiplier spectrum. -/
theorem actual_huang_polynomial_traces_nonneg (b : HuangBump) (L : ℝ) (Q : ℕ)
    (p : Polynomial ℝ) (hL : 0 ≤ L) (hY : 1 ≤ truncationHeight L Q) {ι : Type*}
    (basis : HilbertBasis ι ℂ (Lp ℂ 2 SourceArea))
    (hp : ∀ x ∈ spectrum ℝ (actualHuangBumpOperator A B W g n hs X hn b),
      0 ≤ (Polynomial.X * p).eval x)
    (hFull : let χ := actualTruncationCutoff A B W g n hs X (truncationHeight L Q) hY
      let T := actualHuangPolynomial A B W g n hs X hn b p
      HasSum (fun i => inner ℂ (basis i) (χ (T (χ (basis i)))))
        ((actualTrace A B W g n hs X b Q p L : ℝ) : ℂ)) :
    0 ≤ actualTrace A B W g n hs X b Q p L ∧
      0 ≤ actualRemovedTrace A B W g n hs X b Q p L := by
  dsimp only at hFull
  let M := actualHuangBumpOperator A B W g n hs X hn b
  let f := fun x : ℝ => (Polynomial.X * p).eval x
  let T := actualHuangPolynomial A B W g n hs X hn b p
  let χ := actualTruncationCutoff A B W g n hs X (truncationHeight L Q) hY
  let c := sourceNormalizedConstant A g n X
  let Z : Lp ℂ 2 SourceArea →L[ℂ] Lp ℂ 2 SourceArea := 1 - InnerProductSpace.rankOne ℂ c c
  have hM : IsSelfAdjoint M := (actualHuangBumpOperator_positive A B W g n hs X hn b).1
  have hCfc : cfc f M = T := cfc_polynomial (Polynomial.X * p) M hM
  have hSelf : IsSelfAdjoint T := hCfc ▸ cfc_predicate f M
  have hPos : 0 ≤ T := hCfc ▸ cfc_nonneg hp
  have hInner (u : Lp ℂ 2 SourceArea) : 0 ≤ (inner ℂ u (T u)).re :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hPos).re_inner_nonneg_right u
  have hχ := actualTruncationCutoff_selfAdjoint A B W g n hs X (truncationHeight L Q) hY
  have hRemoved := actual_huang_removed_polynomial_diagonal A B W g n hs X hn
    b L Q p hL hY basis hFull
  constructor
  · have hSum := Complex.hasSum_re hFull
    simp only [Complex.ofReal_re] at hSum
    rw [← hSum.tsum_eq]
    apply tsum_nonneg
    intro i
    change 0 ≤ (inner ℂ (basis i) (χ (T (χ (basis i))))).re
    rw [← ContinuousLinearMap.adjoint_inner_left χ, hχ.adjoint_eq]
    exact hInner _
  · have hSum := Complex.hasSum_re hRemoved
    simp only [Complex.ofReal_re] at hSum
    rw [← hSum.tsum_eq]
    apply tsum_nonneg
    intro i
    change 0 ≤ (inner ℂ (basis i) (χ (T (Z (χ (basis i)))))).re
    have hComp : inner ℂ (χ (basis i)) (T (Z (χ (basis i)))) =
        inner ℂ (Z (χ (basis i))) (T (Z (χ (basis i)))) :=
      selfAdjoint_inner_constant_complement T hSelf c (χ (basis i))
        (sourceNormalizedConstant_norm A B g n X hs)
        (((Polynomial.X * p).eval (huangMultiplierA b) : ℝ) : ℂ)
        (actualHuangPolynomial_constant A B W g n hs X hn b p)
    rw [← ContinuousLinearMap.adjoint_inner_left χ, hχ.adjoint_eq, hComp]
    exact hInner _

/-- The Hilbert–Schmidt mass of the literal square-root cutoff is the
original positive base trace. -/
theorem actual_huang_cutoff_square_mass_hasSum
    (b : HuangBump) (L : ℝ) (Q : ℕ) (hY : 1 ≤ truncationHeight L Q) {ι : Type*}
    (basis : HilbertBasis ι ℂ (Lp ℂ 2 SourceArea))
    (hFull : let χ := actualTruncationCutoff A B W g n hs X (truncationHeight L Q) hY
      let T := actualHuangPolynomial A B W g n hs X hn b 1
      HasSum (fun i => inner ℂ (basis i) (χ (T (χ (basis i)))))
        ((actualTrace A B W g n hs X b Q 1 L : ℝ) : ℂ)) :
    let χ := actualTruncationCutoff A B W g n hs X (truncationHeight L Q) hY
    let R := actualHuangBumpSqrt A B W g n hs X hn b
    HasSum (fun i => ‖R (χ (basis i))‖^2) (actualTrace A B W g n hs X b Q 1 L) := by
  dsimp only
  let χ := actualTruncationCutoff A B W g n hs X (truncationHeight L Q) hY
  let R := actualHuangBumpSqrt A B W g n hs X hn b
  let S := R.comp χ
  let M := actualHuangBumpOperator A B W g n hs X hn b
  have hBase (i : ι) :
      χ (actualHuangPolynomial A B W g n hs X hn b 1 (χ (basis i))) =
        S.adjoint (S (basis i)) := by
    have hSandwich := actual_huang_polynomial_sandwich A B W g n hs X hn b 1
      (truncationHeight L Q) hY
    have h := congrArg (fun T : Lp ℂ 2 SourceArea →L[ℂ] Lp ℂ 2 SourceArea => T (basis i)) hSandwich
    change χ (actualHuangPolynomial A B W g n hs X hn b 1 (χ (basis i))) =
      S.adjoint ((aeval M 1) (S (basis i))) at h
    simpa only [map_one,one_apply_eq_self] using h
  have hRaw := Complex.hasSum_re hFull
  change HasSum (fun i => (inner ℂ (basis i)
    (χ (actualHuangPolynomial A B W g n hs X hn b 1 (χ (basis i))))).re)
    ((actualTrace A B W g n hs X b Q 1 L : ℂ).re) at hRaw
  simp only [hBase,ContinuousLinearMap.adjoint_inner_right,inner_self_eq_norm_sq_to_K,
    Complex.ofReal_re] at hRaw
  convert hRaw using 1
  funext i
  change ‖S (basis i)‖^2 = ((‖S (basis i)‖ : ℂ)^2).re
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

/-- The original fixed-surface cutoff sandwich is trace class for every
bounded middle multiplier. One can also apply it to the composition of
the multiplier with the original constant-complement projection. -/
theorem actual_huang_truncation_rankOne_series
    (b : HuangBump) (L : ℝ) (Q : ℕ) (hY : 1 ≤ truncationHeight L Q) {ι : Type*}
    (basis : HilbertBasis ι ℂ (Lp ℂ 2 SourceArea))
    (V : Lp ℂ 2 SourceArea →L[ℂ] Lp ℂ 2 SourceArea)
    (hFull : let χ := actualTruncationCutoff A B W g n hs X (truncationHeight L Q) hY
      let T := actualHuangPolynomial A B W g n hs X hn b 1
      HasSum (fun i => inner ℂ (basis i) (χ (T (χ (basis i)))))
        ((actualTrace A B W g n hs X b Q 1 L : ℝ) : ℂ)) :
    let χ := actualTruncationCutoff A B W g n hs X (truncationHeight L Q) hY
    let S := (actualHuangBumpSqrt A B W g n hs X hn b).comp χ
    let D := fun i => InnerProductSpace.rankOne ℂ
      (S.adjoint (V (basis i))) (S.adjoint (basis i))
    Summable (fun i => ‖D i‖) ∧ HasSum D (S.adjoint.comp (V.comp S)) :=
  hilbert_schmidt_sandwich_rankOne_series basis _ V
    (actual_huang_cutoff_square_mass_hasSum A B W g n hs X hn b L Q hY basis hFull).summable

/-- The same-surface norm comparison (5.29), for the original
polynomial quotient norm and the same positive base diagonal. -/
theorem actual_huang_polynomial_trace_domination_of_full
    (b : HuangBump) (L : ℝ) (Q : ℕ) (p : Polynomial ℝ)
    (hY : 1 ≤ truncationHeight L Q) {ι : Type*}
    (basis : HilbertBasis ι ℂ (Lp ℂ 2 SourceArea))
    (hFull : ∀ q ∈ ({1, p} : Set (Polynomial ℝ)),
      let χ := actualTruncationCutoff A B W g n hs X (truncationHeight L Q) hY
      let T := actualHuangPolynomial A B W g n hs X hn b q
      HasSum (fun i => inner ℂ (basis i) (χ (T (χ (basis i)))))
        ((actualTrace A B W g n hs X b Q q L : ℝ) : ℂ)) :
    0 ≤ actualTrace A B W g n hs X b Q 1 L ∧
      |actualTrace A B W g n hs X b Q p L| ≤ huangPolynomialNorm b p *
        actualTrace A B W g n hs X b Q 1 L := by
  let M := actualHuangBumpOperator A B W g n hs X hn b
  let R := actualHuangBumpSqrt A B W g n hs X hn b
  let χ := actualTruncationCutoff A B W g n hs X (truncationHeight L Q) hY
  let S := R.comp χ
  let V := aeval M p
  have hM : IsSelfAdjoint M := (actualHuangBumpOperator_positive A B W g n hs X hn b).1
  have hProps := actualHuangBumpOperator_positive A B W g n hs X hn b
  have hRange : spectrum ℝ M ⊆ Set.Icc 0 (huangMultiplierA b) := fun x hx =>
    ⟨(StarOrderedRing.nonneg_iff_spectrum_nonneg (R := ℝ) M hM).mp hProps.2.1 x hx,
      (le_algebraMap_iff_spectrum_le hM).mp hProps.2.2.1 x hx⟩
  have ha : 0 ≤ huangMultiplierA b :=
    zero_le_one.trans (CriticalCountProof.bump_multiplier_gt_one b).le
  have hNorm := huangPolynomialBound_norm b p ha
  have hV : ‖V‖ ≤ huangPolynomialNorm b p := by
    change ‖aeval M p‖ ≤ _
    rw [← cfc_polynomial p M hM]
    exact norm_cfc_le hNorm.1 fun x hx => by
      rw [Real.norm_eq_abs]
      exact hNorm.2 x (hRange hx)
  have hRow (q : Polynomial ℝ) (i : ι) :
      χ (actualHuangPolynomial A B W g n hs X hn b q (χ (basis i))) =
        S.adjoint ((aeval M q) (S (basis i))) := by
    have hS := actual_huang_polynomial_sandwich A B W g n hs X hn b q
      (truncationHeight L Q) hY
    exact congrArg (fun T : Lp ℂ 2 SourceArea →L[ℂ] Lp ℂ 2 SourceArea => T (basis i)) hS
  have hMassSum : HasSum (fun i => ‖S (basis i)‖^2) (actualTrace A B W g n hs X b Q 1 L) :=
    actual_huang_cutoff_square_mass_hasSum A B W g n hs X hn b L Q hY basis (hFull 1 (by simp))
  have hComp : HasSum (fun i => inner ℂ (basis i) (S.adjoint (V (S (basis i)))))
      ((actualTrace A B W g n hs X b Q p L : ℝ) : ℂ) := by
    have hRaw := hFull p (by simp)
    change HasSum (fun i => inner ℂ (basis i)
      (χ (actualHuangPolynomial A B W g n hs X hn b p (χ (basis i)))))
      ((actualTrace A B W g n hs X b Q p L : ℝ) : ℂ) at hRaw
    simpa only [hRow,V] using hRaw
  have hAbs := (actual_truncation_bounded_multiplier_diagonal A B W g n hs X
    b L Q basis S V hMassSum.summable hMassSum.tsum_eq (huangPolynomialNorm b p) hV).2.2
  rw [hComp.tsum_eq,Complex.ofReal_re] at hAbs
  exact ⟨hMassSum.tsum_eq ▸ tsum_nonneg (fun i => sq_nonneg ‖S (basis i)‖), hAbs⟩

end WP.V5.AmbientSpectral
