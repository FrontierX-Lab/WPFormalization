import Papers.WP.Proof.Geometry.Node.ProjectiveLineInfinityComplement
import Papers.WP.Proof.Geometry.Node.ProjectiveLineIntegral
import Mathlib.Algebra.Polynomial.Homogenize

/-! Describe actual open subschemes of the original projective line by
homogenizing the principal open of its finite affine line. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory HomogeneousLocalization Polynomial TopologicalSpace
open WP.Geometry.ProjectiveNodeComponents WP.Geometry.ProjectiveBranchCover
open WP.Geometry.ProjectiveLineSpecialPoints WP.Geometry.ProjectiveLineRigidity
open WP.Geometry.ProjectiveLineGeometry Submodule.IsPrincipal
open scoped WP.Geometry.ProjectiveNode WP.Geometry.ProjectiveNodeComponents

namespace WP.AlgebraicGeometry.MarkedCurves

variable (K : Type) [Field K]

local instance : IsOpenImmersion (lineChartEmbedding K) := lineChartEmbedding_isOpenImmersion K

private theorem exists_polynomial_basicOpen (U : Opens (PrimeSpectrum (Polynomial K))) :
    ∃ p : Polynomial K, U = PrimeSpectrum.basicOpen p := by
  let S : Set (PrimeSpectrum (Polynomial K)) := U
  have hClosed : IsClosed Sᶜ := U.isOpen.isClosed_compl
  obtain ⟨I,hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal Sᶜ).mp hClosed
  refine ⟨generator I, ?_⟩
  apply Opens.ext
  change S = _
  rw [PrimeSpectrum.basicOpen_eq_zeroLocus_compl, ← PrimeSpectrum.zeroLocus_span,
    Ideal.span_singleton_generator, ← hI, compl_compl]

private theorem eval_homogenize_one_zero (p : Polynomial K) (n : ℕ) :
    MvPolynomial.eval ![1, 0] (p.homogenize n) = p.coeff n := by
  classical
  rw [Polynomial.homogenize, map_sum, Finset.sum_eq_single (n,0)]
  · simp [MvPolynomial.eval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two]
  · intro j hj hne
    have hJ : j.2 ≠ 0 := by
      intro hz
      apply hne
      have hs := Finset.mem_antidiagonal.mp hj
      exact Prod.ext (by omega) hz
    simp [MvPolynomial.eval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two, hJ]
  · intro h
    exact (h (Finset.mem_antidiagonal.mpr (Nat.add_zero _))).elim

private theorem infinity_homogenize_eval (p : Polynomial K) (n : ℕ) :
    Polynomial.eval (0 : K) (lineEvaluation K (flipGraded K (p.homogenize n))) = p.coeff n := by
  have h : (Polynomial.evalRingHom (0 : K)).comp
      ((lineEvaluation K).toRingHom.comp (flipGraded K).toRingHom) =
      MvPolynomial.eval (![1, 0] : Fin 2 → K) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [lineEvaluation, flipGraded, flipPolynomial]
    · intro i
      fin_cases i <;> simp [lineEvaluation, flipGraded, flipPolynomial]
  exact (RingHom.congr_fun h (p.homogenize n)).trans (eval_homogenize_one_zero K p n)

private abbrev hpoly (p : Polynomial K) (n : ℕ) :=
  Proj.basicOpen (lineGrading K) (p.homogenize n)

set_option maxHeartbeats 1100000 in
-- The actual Proj localization and the polynomial chart are identified explicitly.
private theorem lineChart_preimage_hpoly (p : Polynomial K) (n : ℕ)
    (hn : 0 < n) (hle : p.natDegree ≤ n) :
    lineChartEmbedding K ⁻¹ᵁ hpoly K p n = PrimeSpectrum.basicOpen p := by
  change (Spec.map (CommRingCat.ofHom (lineChartEquiv K).toRingHom) ≫
    Proj.awayι _ _ _ _) ⁻¹ᵁ Proj.basicOpen _ _ = _
  erw [Scheme.Hom.comp_preimage, Proj.awayι_preimage_basicOpen
    (𝒜 := lineGrading K) (f_deg := lineZDegree K) (hm := Nat.zero_lt_one)
    (g_deg := Polynomial.isHomogeneous_homogenize p) hn, SpecMap_preimage_basicOpen]
  congr 1
  change lineChartEvaluation K
    (Away.isLocalizationElem (lineZDegree K) (Polynomial.isHomogeneous_homogenize p)) = p
  rw [Away.isLocalizationElem, lineChartEvaluation_mk, pow_one]
  exact Polynomial.aeval_homogenize_X_one p hle

set_option maxHeartbeats 1300000 in
-- The original inverse chart and its actual residue section give leading coefficients.
private theorem infinityPoint_preimage_hpoly (p : Polynomial K) (n : ℕ) (hn : 0 < n) :
    infinityPoint K ⁻¹ᵁ hpoly K p n = PrimeSpectrum.basicOpen (p.coeff n) := by
  change (Spec.map (CommRingCat.ofHom (Polynomial.aeval (0 : K)).toRingHom) ≫
    Spec.map (CommRingCat.ofHom
      (WP.Geometry.ProjectiveLineInfinity.polynomialEquiv K).toRingHom) ≫
    Proj.awayι _ _ _ _) ⁻¹ᵁ Proj.basicOpen _ _ = _
  erw [Scheme.Hom.comp_preimage, Scheme.Hom.comp_preimage, Proj.awayι_preimage_basicOpen
    (𝒜 := lineGrading K) (f_deg := WP.Geometry.ProjectiveLineInfinity.degree K)
    (hm := Nat.zero_lt_one) (g_deg := Polynomial.isHomogeneous_homogenize p) hn,
    SpecMap_preimage_basicOpen]
  congr 1
  change Polynomial.eval (0 : K) (lineChartEvaluation K
    (WP.Geometry.ProjectiveLineInfinity.toPrimary K
      (Away.isLocalizationElem (WP.Geometry.ProjectiveLineInfinity.degree K)
        (Polynomial.isHomogeneous_homogenize p)))) = p.coeff n
  rw [Away.isLocalizationElem, WP.Geometry.ProjectiveLineInfinity.toPrimary_mk,
    lineChartEvaluation_mk, pow_one]
  exact infinity_homogenize_eval K p n

private theorem lineChart_opensRange :
    (lineChartEmbedding K).opensRange = lineZChart K := by
  unfold lineChartEmbedding
  rw [Scheme.Hom.opensRange_comp_of_isIso, Scheme.Opens.opensRange_ι]

private theorem projectiveLineOpens_eq_of_both_preimages
    {U V : (projectiveLine K).Opens}
    (hA : lineChartEmbedding K ⁻¹ᵁ U = lineChartEmbedding K ⁻¹ᵁ V)
    (hI : infinityPoint K ⁻¹ᵁ U = infinityPoint K ⁻¹ᵁ V) : U = V := by
  apply Opens.ext
  ext p
  by_cases h : p ∈ lineZChart K
  · have hr : p ∈ Set.range (lineChartEmbedding K) := by
      change p ∈ (lineChartEmbedding K).opensRange
      rwa [lineChart_opensRange]
    obtain ⟨z,rfl⟩ := hr
    change z ∈ lineChartEmbedding K ⁻¹ᵁ U ↔ z ∈ lineChartEmbedding K ⁻¹ᵁ V
    rw [hA]
  · have hr : p ∈ Set.range (infinityPoint K) := by rw [infinity_range]; exact h
    obtain ⟨z,rfl⟩ := hr
    change z ∈ infinityPoint K ⁻¹ᵁ U ↔ z ∈ infinityPoint K ⁻¹ᵁ V
    rw [hI]

private theorem infinityPreimage_eq_top {U : (projectiveLine K).Opens}
    (h : infinityPoint K (default : PrimeSpectrum K) ∈ U) :
    infinityPoint K ⁻¹ᵁ U = ⊤ := by
  apply top_unique
  intro z _
  have hz : z = (default : PrimeSpectrum K) := Subsingleton.elim _ _
  change infinityPoint K z ∈ U
  rw [hz]
  exact h

private theorem infinityPreimage_eq_bot {U : (projectiveLine K).Opens}
    (h : infinityPoint K (default : PrimeSpectrum K) ∉ U) :
    infinityPoint K ⁻¹ᵁ U = ⊥ := by
  apply bot_unique
  intro z hz
  change infinityPoint K z ∈ U at hz
  exact (h (Subsingleton.elim z (default : PrimeSpectrum K) ▸ hz)).elim

private theorem basicOpen_eq_top_of_unit {R : Type} [CommRing R] {a : R} (h : IsUnit a) :
    PrimeSpectrum.basicOpen a = ⊤ := by
  apply top_unique
  intro x _
  change a ∉ x.asIdeal
  intro hx
  exact x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem x.asIdeal hx h)

set_option maxHeartbeats 1400000 in
-- The actual finite chart and the original infinity section cover the underlying points.
/-- Every proper open of the original projective line over any field is
affine. Its finite polynomial coordinate determines a homogeneous basic
open containing exactly the original points. -/
theorem actualProjectiveLine_properOpen_isAffineOpen (U : (projectiveLine K).Opens)
    (hU : U ≠ ⊤) : IsAffineOpen U := by
  obtain ⟨p,hp⟩ := exists_polynomial_basicOpen K (lineChartEmbedding K ⁻¹ᵁ U)
  classical
  by_cases hI : infinityPoint K (default : PrimeSpectrum K) ∈ U
  · let : IrreducibleSpace (projectiveLine K) := projectiveLine_irreducible K
    have hN : (lineZChart K : Set (projectiveLine K)).Nonempty := by
      obtain ⟨z⟩ := (inferInstance : Nonempty (PrimeSpectrum (Polynomial K)))
      refine ⟨lineChartEmbedding K z, ?_⟩
      rw [← lineChart_opensRange K]
      exact ⟨z,rfl⟩
    have hDense := (lineZChart K).isOpen.dense hN
    have hp₀ : p ≠ 0 := by
      intro e
      have hPop : lineChartEmbedding K ⁻¹ᵁ U = ⊥ := hp.trans (e ▸ PrimeSpectrum.basicOpen_zero)
      obtain ⟨x,hx,hxU⟩ := hDense.exists_mem_open U.isOpen ⟨_,hI⟩
      have hx' : x ∈ Set.range (lineChartEmbedding K) := by
        change x ∈ (lineChartEmbedding K).opensRange
        rwa [lineChart_opensRange]
      obtain ⟨z,rfl⟩ := hx'
      change z ∈ lineChartEmbedding K ⁻¹ᵁ U at hxU
      rw [hPop] at hxU
      exact hxU
    have hn : 0 < p.natDegree := by
      apply Nat.pos_of_ne_zero
      intro h0
      have hc := Polynomial.eq_C_of_natDegree_eq_zero h0
      have hcp : IsUnit (p.coeff 0) := by
        apply isUnit_iff_ne_zero.mpr
        exact fun e => hp₀ (hc.trans (e ▸ map_zero Polynomial.C))
      have hpu : IsUnit p := hc.symm ▸ hcp.map Polynomial.C
      apply hU
      apply projectiveLineOpens_eq_of_both_preimages K
      · refine hp.trans ?_
        rw [Scheme.Hom.preimage_top]
        exact basicOpen_eq_top_of_unit hpu
      · rw [Scheme.Hom.preimage_top]
        exact infinityPreimage_eq_top K hI
    have h : U = hpoly K p p.natDegree := by
      apply projectiveLineOpens_eq_of_both_preimages K
      · exact hp.trans (lineChart_preimage_hpoly K p _ hn le_rfl).symm
      · rw [infinityPreimage_eq_top K hI, infinityPoint_preimage_hpoly K p _ hn]
        exact (basicOpen_eq_top_of_unit
          (isUnit_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp₀))).symm
    rw [h]
    exact Proj.isAffineOpen_basicOpen (lineGrading K) _
      (Polynomial.isHomogeneous_homogenize p) hn
  · let n := p.natDegree + 1
    have hn : 0 < n := Nat.zero_lt_succ _
    have h : U = hpoly K p n := by
      apply projectiveLineOpens_eq_of_both_preimages K
      · exact hp.trans (lineChart_preimage_hpoly K p n hn (Nat.le_succ _)).symm
      · rw [infinityPreimage_eq_bot K hI, infinityPoint_preimage_hpoly K p n hn,
          Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _),
          PrimeSpectrum.basicOpen_zero]
    rw [h]
    exact Proj.isAffineOpen_basicOpen (lineGrading K) _
      (Polynomial.isHomogeneous_homogenize p) hn

end WP.AlgebraicGeometry.MarkedCurves
