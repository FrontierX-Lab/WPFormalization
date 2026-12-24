import Papers.WP.Proof.Statements.IntersectionInterface
import Papers.WP.Proof.External.PainleveDefinitions
import Papers.WP.Proof.External.PainleveGIKM
import Papers.WP.Proof.HigherOrder.PainleveLeadingFromGIKM
import Papers.WP.Proof.Intersection.ItzyksonZuber

/-! Mature Itzykson--Zuber and zero-instanton Painleve I inputs.

PI-IZ: Itzykson--Zuber, hep-th/9201001, p.39 Eqs.(6.7)--(6.10).
The phi coefficients are the uniquely normalized formal solution with phi_0=-1.
In GIKM's convention they are -2^g u_{g,0}. The identification for an arbitrary PsiTheory is proved from the actual
coefficient recurrence, string/dilaton, and the independently registered first
integrated KdV equation, now proved from the constructed numerical tau theory.

PI-LEADING: Garoufalidis--Its--Kapaev--Marino, arXiv:1002.3634v3, p.2
Eqs.(1.1)--(1.5), and Section2.3, especially (2.35)--(2.37).
Here A=8 sqrt(3)/5, S1=-i*3^(1/4)/(2 sqrt(pi)); pi*i/S1 is the negative
real factor -pi/stokesAmplitude. The asserted limit is only the classical
leading normalization, not the target paper's growing-order Gevrey estimate.

All u coefficients below are the actual rational recurrence defined in
EndpointFormal, which matches GIKM (1.3). No arbitrary coefficient family,
profile estimate, transport equation, uniform remainder or new theorem is
introduced as an external input.
-/
noncomputable section
namespace WP.External
open Filter
open scoped Topology

@[blueprint "ext:iz"]
def phiCoefficient (g : ℕ) : ℝ :=
  -(2 : ℝ)^g*(HigherOrder.zeroInstantonCoefficient g : ℝ)

/- Classical Eq.(6.10), including the fixed IZ/Painleve normalization. -/
@[blueprint "ext:iz"]
theorem itzykson_zuber (P : PsiTheory) (g : ℕ) (hg : 2 ≤ g) :
    pure P g (List.replicate (3*g-3) 2) =
      (2 : ℝ)^g*((3*g-3).factorial : ℝ)*phiCoefficient g /
        (((5*g-5 : ℕ) : ℝ)*((5*g-3 : ℕ) : ℝ)) := by
  simpa only [phiCoefficient] using WP.itzykson_zuber_from_kdv P g hg

/- The relative inverse-genus error is explicitly classical: GIKM (2.39),p.12.
The constant is fixed; it has no truncation-order or WP parameter uniformity.
The rate is now proved from the registered GIKM leading jump and coefficient
contour; existence of that actual analytic family remains the PI-CONTOUR root. -/
@[blueprint "ext:painleve-leading"]
theorem painleve_leading_error :
    ∃ C : ℝ, 0 < C ∧ ∃ g₀ : ℕ, 2 ≤ g₀ ∧ ∀ g ≥ g₀,
      |normalizedZeroInstanton g-1| ≤ C/(g : ℝ) := by
  obtain ⟨G⟩ := PainleveAnalytic.exists_gikm_data
  exact HigherOrder.painleve_leading_error_of_gikm G

/- The classical limit follows from the preceding proved reduction to GIKM contour data. -/
@[blueprint "ext:painleve-leading"]
theorem painleve_leading : Tendsto normalizedZeroInstanton atTop (𝓝 1) := by
  obtain ⟨C,hC,g₀,hg₀,he⟩ := painleve_leading_error
  apply tendsto_sub_nhds_zero_iff.mp
  refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat C)
  filter_upwards [eventually_ge_atTop g₀] with g hg
  simpa only [Real.norm_eq_abs] using he g hg

end WP.External
