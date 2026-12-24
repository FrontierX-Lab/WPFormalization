import Papers.WP.Proof.Spectral.Huang.AmbientSource.AbelKernel.DetectorCount

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w z

open MeasureTheory Set
open scoped CStarAlgebra ENNReal InnerProductSpace
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Spectral WP.V5.Spectral.DetectorProof

namespace WP.V5.AmbientSpectral

variable {Psi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Psi}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  {hc : CompleteAmbient A} (B : SourceBundle A hc) (W : ClassicalWPSource B)
  (g n : ℕ) (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0))

local notation "Surface" => BorderedGeometry.surface (AmbientRealization.model A g n X)
local notation "E" => Lp ℂ 2 (QuotientSurface.area Surface)

/-- On the exact physical truncation, the Hilbert diagonal of a signed
Huang polynomial is the same geometric Abel diagonal. The positive
base compression supplies the trace-class estimate. -/
theorem actualHuangPolynomial_hasSum_signed_full_diagonal (hn : 1 ≤ n)
    (b : HuangBump) (p : Polynomial ℝ) (L : ℝ) (Q : ℕ) (hL : 0 ≤ L)
    {ι : Type z} (basis : HilbertBasis ι ℂ E) :
    let Y := truncationHeight L Q
    let hY := truncationHeight_ge_one L Q hL
    let χ := actualTruncationCutoff A B W g n hs X Y hY
    let T := actualHuangPolynomial A B W g n hs X hn b p
    HasSum (fun i => inner ℂ (basis i) (χ (T (χ (basis i)))))
      ((actualTrace A B W g n hs X b Q p L : ℝ) : ℂ) := by
  intro Y hY χ T
  letI : IsFiniteMeasure (Surface).area := ⟨lt_top_iff_ne_top.mpr (Surface).finite_area⟩
  letI : ProperSpace (Surface).Point :=
    WP.V5.Stage1.IntrinsicCompletion.quotient_surface_proper Surface
  let C := truncation A B W g n hs X Y
  let f := huangPolynomialTest b (Polynomial.X * p)
  let K (x y : (Surface).Point) : ℂ := originalSourceAbelKernel A B W g n hs X f x y
  let Z := actualHuangBumpSqrt A B W g n hs X hn b
  let S := Z.comp χ
  let V := Polynomial.aeval (actualHuangBumpOperator A B W g n hs X hn b) p
  let a (i : ι) := S.adjoint (V (basis i))
  let c (i : ι) := S.adjoint (basis i)
  have hBase : ∀ x ∈ Icc 0 (huangMultiplierA b), 0 ≤ (Polynomial.X * (1 : Polynomial ℝ)).eval x := by
    intro x hx
    simpa only [mul_one, Polynomial.eval_X] using hx.1
  have hBaseFull := actualHuangPolynomial_hasSum_full_diagonal A B W g n hs X hn b 1 L Q hL hBase basis
  have hRank :
      Summable (fun i => ‖InnerProductSpace.rankOne ℂ (a i) (c i)‖) ∧
        HasSum (fun i => InnerProductSpace.rankOne ℂ (a i) (c i)) (S.adjoint.comp (V.comp S)) :=
    actual_huang_truncation_rankOne_series A B W g n hs X hn b L Q hY basis V hBaseFull
  have hSand : χ.comp (T.comp χ) = S.adjoint.comp (V.comp S) :=
    actual_huang_polynomial_sandwich A B W g n hs X hn b p Y hY
  rw [← hSand] at hRank
  have hAdj : IsSelfAdjoint χ := actualTruncationCutoff_selfAdjoint A B W g n hs X Y hY
  have hIdem : χ.comp χ = χ := actualTruncationCutoff_idempotent A B W g n hs X Y hY
  have hFix (i : ι) : χ (a i) = a i := by
    have hai : a i = χ (Z.adjoint (V (basis i))) := by
      simp only [a, S, ContinuousLinearMap.adjoint_comp, hAdj.adjoint_eq, ContinuousLinearMap.comp_apply]
    rw [hai, ← ContinuousLinearMap.comp_apply, hIdem]
  obtain ⟨R, hR, hSmooth, hEven, hf, _, _, _⟩ := huangBruin_radial_multiplier_data b p
  have hKernel : Continuous (Function.uncurry K) := Complex.continuous_ofReal.comp
    (originalSourceAbelKernel_continuous A B W g n hs X f hSmooth hEven hR hf)
  have hCompact : IsCompact C := actual_truncation_compact A B W g n hs X Y hY
  have hχRep (u : E) : ⇑(χ u) =ᵐ[(Surface).area] C.indicator u :=
    actualTruncationCutoff_coe A B W g n hs X Y hY u
  have hRows : ∀ u : E, ∀ᵐ x ∂(Surface).area,
      χ (T (χ u)) x = ∫ y, twoSidedTruncationKernel C K x y * u y ∂(Surface).area :=
    actualHuangPolynomial_cutoff_Abel_rows A B W g n hs X hn b p Y hY
  have hFull := truncation_kernel_hasSum_of_rankOne_rows (Surface).area hCompact.isClosed.measurableSet
    hCompact (Subset.rfl : C ⊆ C) basis χ T hχRep a c hRank.1 hRank.2 hFix K hKernel.continuousOn hRows
  have hDiagonal : (∫ x in C, K x x ∂(Surface).area) =
      ((actualTrace A B W g n hs X b Q p L : ℝ) : ℂ) := by
    change (∫ x in C, (originalSourceAbelKernel A B W g n hs X f x x : ℂ) ∂(Surface).area) = _
    rw [integral_complex_ofReal, originalSourceAbelKernel_cutoff_diagonal A B W g n hs X b p L Q]
  rwa [hDiagonal] at hFull

end WP.V5.AmbientSpectral

namespace WP.V5.Spectral.SharpFirstMoment

/-- The exact source trace domination obtained from the original signed
Hilbert diagonal and the original positive base polynomial. -/
theorem polynomial_trace_domination_proved {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (B : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
    (b : HuangBump) (d : HuangPolynomialData G H A b)
    (g n Q : ℕ) (hg : 3 ≤ g) (hn : 1 ≤ n) (_hQ : 1 ≤ Q)
    (p : Polynomial ℝ) (_hdeg : (Polynomial.X * p).natDegree ≤ Q)
    (X : G.Moduli g n (fun _ => 0)) :
    0 ≤ actualTrace A B W g n (by unfold WP.Stable; omega) X b Q 1 d.length ∧
      |actualTrace A B W g n (by unfold WP.Stable; omega) X b Q p d.length| ≤
        huangPolynomialNorm b p *
          actualTrace A B W g n (by unfold WP.Stable; omega) X b Q 1 d.length := by
  let hs : WP.Stable g n := by unfold WP.Stable; omega
  have hL : 0 ≤ d.length := zero_le_one.trans d.length_ge_one
  let hY := truncationHeight_ge_one d.length Q hL
  obtain ⟨_, basis, _⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 (A.ambient.model g n X).surface.area)
  have hDom := WP.V5.AmbientSpectral.actual_huang_polynomial_trace_domination_of_full A.ambient
    B W g n hs X hn b d.length Q p hY basis (fun q _ =>
      WP.V5.AmbientSpectral.actualHuangPolynomial_hasSum_signed_full_diagonal A.ambient B W
        g n hs X hn b q d.length Q hL basis)
  simpa only [WP.V5.AmbientSpectral.actualTrace_legacy] using hDom

end WP.V5.Spectral.SharpFirstMoment
