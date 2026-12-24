import Papers.WP.Proof.Analysis.Painleve.NativeBranchAgreement
import Papers.WP.Proof.Analysis.Painleve.ActualNativeSmall
import Papers.WP.Proof.Analysis.Painleve.GIKMFamily

noncomputable section
namespace WP.Analysis.PainleveCommonRealization
open Complex Set Filter PainleveBorel PainleveGIKMActual
open WP.External.PainleveAnalytic
open scoped Topology

/-- Both actual PI constructions recover the same actual Laplace function
where the two genuine logarithm branches agree. -/
lemma baseSolution_comp_coordinate_eq {x : ℂ} (hx : 0 < x.re)
    (hD : x ∈ principalLaplaceDomain 1) :
    baseSolution (PainleveNativeActual.coordinate x) =
      actualNativePI .lower (PainleveNativeActual.coordinate x) := by
  have hbase := baseSolution_reconstruct (principalLaplaceDomain_subset 1 hD)
  rw [coordinate_quarter_eq_of_re_pos hx, fifthRoot_quarter_eq_of_re_pos hx] at hbase
  have hh : PainleveNativeActual.nativeTransform (actualNativePI .lower) x =
      gluedNativeLaplace 1 x := by
    have hD' : x ∈ principalLaplaceDomain (-sideSign .lower) := by
      simpa only [sideSign, neg_neg] using hD
    simpa only [actualNativeSolution, sideSign, neg_neg] using
      actualNativeSolution_eq_laplace .lower hD'
  have hnative := PainleveNativeActual.nativeTransform_reconstruct (actualNativePI .lower) x
  rw [hh] at hnative
  exact hbase.trans hnative

/-- A positive real point in the actual common Laplace domain provides a
full complex germ of agreement; the nonzero coordinate derivative transports
this germ to the PI plane. -/
lemma baseSolution_eq_actualNativePI_lower_germ :
    ∃ z : ℂ, baseSolution =ᶠ[𝓝 z] actualNativePI .lower := by
  obtain ⟨R,hR,hD⟩ := right_sector_subset_principalLaplaceDomain
    (by norm_num : |(1 : ℝ)| = 1) (Real.pi / 4) (by positivity) (by linarith [Real.pi_pos])
  have hxD : (R : ℂ) ∈ principalLaplaceDomain 1 := by
    simpa only [ray, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] using
      hD R 0 le_rfl (by simp; linarith [Real.pi_pos])
  have hxre : 0 < (R : ℂ).re := hR
  have hslit : (R : ℂ)/(PainleveNativeActual.action : ℂ) ∈ Complex.slitPlane :=
    principalLaplaceDomain_coordinate_slit hxD
  have hx0 : (R : ℂ) ≠ 0 := PainleveNativeActual.slit_input_ne_zero hslit
  have hcoord := PainleveNativeActual.coordinate_analyticAt (R : ℂ) hslit
  have hcoord' := PainleveNativeActual.coordinate_deriv_ne_zero (R : ℂ) hx0 hslit
  have he : (fun x => baseSolution (PainleveNativeActual.coordinate x)) =ᶠ[𝓝 (R : ℂ)]
      (fun x => actualNativePI .lower (PainleveNativeActual.coordinate x)) := by
    have hre : ∀ᶠ x : ℂ in 𝓝 (R : ℂ), 0 < x.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hxre
    filter_upwards [hre, (principalLaplaceDomain_open 1).mem_nhds hxD] with x hx hxD'
    exact baseSolution_comp_coordinate_eq hx hxD'
  refine ⟨PainleveNativeActual.coordinate (R : ℂ), ?_⟩
  rw [←hcoord.hasStrictDerivAt.map_nhds_eq hcoord']
  exact he

/-- Literal global equality of the two actual canonical meromorphic PI
functions, including their prescribed values at every pole. -/
theorem baseSolution_eq_actualNativePI_lower : baseSolution = actualNativePI .lower := by
  obtain ⟨z,hz⟩ := baseSolution_eq_actualNativePI_lower_germ
  have he := MeromorphicContinuation.eqOn_of_germ baseSolution_meromorphic
    (actualNativePI_meromorphic .lower) isPreconnected_univ (mem_univ z) hz
  funext w
  exact he (mem_univ w)

/-- The native function used in the existing exact NativeSmall instance is
now identified with the transform of the same actual GIKM base solution. -/
theorem actualNativeSolution_lower_eq_base_transform :
    actualNativeSolution .lower = PainleveNativeActual.nativeTransform baseSolution := by
  rw [baseSolution_eq_actualNativePI_lower]
  rfl

/-- The zero member of the actual five-periodic family is the previously
constructed lower-side global PI function, with no extra assumption. -/
theorem family_zero_eq_actualNativePI_lower : family 0 = actualNativePI .lower :=
  family_zero.trans baseSolution_eq_actualNativePI_lower

/-- The original NativeSmall interface now holds for the transform of the
same base solution that generates the actual GIKM family. -/
theorem base_transform_nativeSmall :
    NativeSmall .lower (PainleveNativeActual.nativeTransform baseSolution) := by
  rw [←actualNativeSolution_lower_eq_base_transform]
  exact actualNativeSolution_nativeSmall .lower

end WP.Analysis.PainleveCommonRealization
