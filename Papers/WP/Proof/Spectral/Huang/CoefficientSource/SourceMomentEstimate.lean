import Papers.WP.Proof.Spectral.Huang.CoefficientSource.MomentSourceObjects
import Papers.WP.Proof.Spectral.Huang.CoefficientSource.MomentGenusBudget
import Papers.WP.Proof.Spectral.Huang.CoefficientSource.MomentNumeratorBudget
import Papers.WP.Proof.Spectral.Huang.CoefficientSource.MomentOrderBudget
import Papers.WP.Proof.Spectral.Huang.CoefficientSource.MomentConstants
import Papers.WP.Proof.Spectral.Huang.AllCusps.ScaledMonomialDictionary

noncomputable section
universe u v w
namespace WP.V5.Spectral.CoefficientComposite
open WP WP.External CriticalCountProof Finset Real

/-- The original additive expansion implies the source geometric moments.
This intermediate lemma displays all scalar absorption conditions; its final
source-facing corollary eliminates the original chosen expansion constant. -/
theorem source_moments_of_expansion {P:PsiTheory}
    (G:WeilPeterssonGeometry.{u,v} P)(H:HyperbolicCurveGeometry.{u,v,w} G)
    (A:HuangCarrierGeometry G H)(b:HuangBump)(L B:ℝ)(C c:ℕ)
    (hC:8 ≤ C)(hL:1 ≤ L)(hB:0 ≤ B)
    (ht:∀t:ℕ,1 ≤ t → HuangTest (huangConvolutionTest b t) ((t:ℝ)*L) B)
    (hexp:OriginalOrbitalExpansion G H (huangCanonicalCoefficients G H A) C)
    (hcC:C+2 ≤ c)(hcK:C*(⌈L⌉₊+2)+2 ≤ c)
    (hBc:B ≤ c)(hec:exp (3*L) ≤ c) :
    SourceGeometricMoments G H A b L c := by
  intro g n q t ht1 htq hgenus
  have hq2 : 2 ≤ q := by omega
  have hq : 1 ≤ q := by omega
  have hs : 1 ≤ n+1 := by omega
  let K := ⌈L⌉₊+2
  let rho := huangOrder (q-2) ((t:ℝ)*L)
  have hrho : rho ≤ K*q := convolution_order_budget q t L htq
  have hdomNat := moment_genus_budget C c K rho q (n+1) (by omega) hcC
    (by dsimp [K];omega) hq hs hrho
  have hdom : (C:ℝ)*(n+1:ℝ)^2+((C*rho:ℕ):ℝ)^C*(n+1:ℝ) ≤ g := by
    have hh : (C:ℝ)*(n+1:ℝ)^2+((C*rho:ℕ):ℝ)^C*(n+1:ℝ) ≤
        ((c*q*(n+1):ℕ):ℝ)^c := by exact_mod_cast hdomNat
    exact hh.trans hgenus
  have hsreal : (1:ℝ) ≤ n+1 := by exact_mod_cast hs
  have hCdom : (C:ℝ) ≤ (C:ℝ)*(n+1:ℝ)^2 :=
    le_mul_of_one_le_right (Nat.cast_nonneg C) (one_le_pow₀ hsreal)
  have hg3 : 3 ≤ g := by
    have hCg : (C:ℝ) ≤ g := hCdom.trans (le_add_of_nonneg_right (by positivity) |>.trans hdom)
    have hC8 : (8:ℝ) ≤ C := by exact_mod_cast hC
    exact_mod_cast (show (3:ℝ) ≤ g by linarith)
  have hgp : (0:ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  have hraw := hexp g n (q-2) (huangConvolutionTest b t) ((t:ℝ)*L) B hg3 (ht t ht1) hdom
  have heq :
      |huangOrbitalExpectation G H g n (huangConvolutionTest b t) ((t:ℝ)*L)/(g:ℝ)-
        ∑j∈Icc 1 (q-1),sourceMomentCoefficient G H A b n t j/(g:ℝ)^j|=
      huangOrbitalRemainder G H (huangCanonicalCoefficients G H A) g n (q-2)
        (huangConvolutionTest b t) ((t:ℝ)*L)/(g:ℝ) := by
    have hseries := normalized_moment_sum
      (huangLeadingOrbital (huangConvolutionTest b t))
      (fun i=>huangCanonicalCoefficients G H A i n (huangConvolutionTest b t)) (q-2) (g:ℝ)
    rw [show q-2+1=q-1 by omega] at hseries
    simp only [sourceMomentCoefficient]
    rw [←hseries,←sub_div,abs_div,abs_of_pos hgp]
    unfold huangOrbitalRemainder
    congr 2
    ring
  have hnum := moment_numerator_budget C c K rho q (n+1) L ((t:ℝ)*L) B
    hcK hq hs hrho hB hBc hec (mul_le_mul_of_nonneg_right (by exact_mod_cast htq.le) (by linarith))
  have hqR : q-2+2=q := by omega
  have hden : (g:ℝ)^(q-2+1)*(g:ℝ)=(g:ℝ)^q := by rw [←pow_succ,hqR]
  rw [heq]
  calc
    _ ≤ (((C*rho:ℕ):ℝ)^(C*rho)/(g:ℝ)^(q-2+1)*
        (n+1:ℝ)^(q-2+2)*exp (3*((t:ℝ)*L))*B)/(g:ℝ) :=
      div_le_div_of_nonneg_right hraw hgp.le
    _ = (((C*rho:ℕ):ℝ)^(C*rho)*(n+1:ℝ)^q*exp (3*((t:ℝ)*L))*B)/(g:ℝ)^q := by
      rw [hqR]
      rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div,div_div,hden]
    _ ≤ _ := div_le_div_of_nonneg_right (by simpa only [Nat.cast_add,Nat.cast_one] using hnum) (by positivity)

/-- A genuine Proposition3.6 constant at the independently defined actual
coefficient family, for all n≥0. Its lower bound can be prescribed before
choosing the constant, so the same witness can govern the coefficient norm. -/
theorem source_geometric_moments_exists {P:PsiTheory}
    (G:WeilPeterssonGeometry.{u,v} P)(H:HyperbolicCurveGeometry.{u,v,w} G)
    (A:HuangCarrierGeometry G H)(b:HuangBump)(cmin:ℕ) :
    ∃ L B:ℝ,1 ≤ L ∧ 0 ≤ B ∧ 1 < huangMultiplierA b ∧
      (∀t:ℕ,1 ≤ t → HuangTest (huangConvolutionTest b t) ((t:ℝ)*L) B) ∧
      ∃c:ℕ,2 ≤ c ∧ cmin ≤ c ∧ SourceGeometricMoments G H A b L c := by
  obtain ⟨L,B,hL,hB,ha,ht⟩ := actual_bump_tests b
  let C := originalExpansionConstant G H A
  obtain ⟨c,hc2,hcC,hcK,hBc,hec⟩ := exists_moment_constant C (⌈L⌉₊+2) L B
  let cf := max c cmin
  refine ⟨L,B,hL,hB,ha,ht,cf,hc2.trans (le_max_left _ _),le_max_right _ _,?_⟩
  exact source_moments_of_expansion G H A b L B C cf
    (originalExpansionConstant_spec G H A).1 hL hB ht
    (actualLimitCoefficients_original_expansion G H A)
    (hcC.trans (le_max_left _ _)) (hcK.trans (le_max_left _ _))
    (hBc.trans (by exact_mod_cast (le_max_left c cmin)))
    (hec.trans (by exact_mod_cast (le_max_left c cmin)))

end WP.V5.Spectral.CoefficientComposite
