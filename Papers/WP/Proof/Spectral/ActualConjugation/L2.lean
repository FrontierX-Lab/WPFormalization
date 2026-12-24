import Papers.WP.Proof.Spectral.ActualConjugation.PDE

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.ActualConjugation
open WP.V5.Task2.CriticalMoving WP.Geometry.HyperbolicModel Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups _root_.Topology ENNReal
variable (Γ:Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Genuine pointwise conjugation of the SAME L2 space, a continuous
REAL-linear map. Its complex semilinearity is proved separately. -/
def actualConjugate : ActualPDE.L2Space Γ→L[ℝ]ActualPDE.L2Space Γ :=
  Complex.conjCLE.toContinuousLinearMap.compLpL 2 (ActualPDE.surfaceArea Γ)

lemma actualConjugate_coe (u:ActualPDE.L2Space Γ) :
    actualConjugate Γ u=ᵐ[ActualPDE.surfaceArea Γ]fun p=>star (u p) :=
  Complex.conjCLE.toContinuousLinearMap.coeFn_compLpL u

lemma actualConjugate_toLp (u:ActualPDE.Surface Γ→ℂ) (hu:MemLp u 2 (ActualPDE.surfaceArea Γ)) :
    actualConjugate Γ (hu.toLp u)=hu.star.toLp (fun p=>star (u p)) := by
  apply Lp.ext
  filter_upwards [actualConjugate_coe Γ (hu.toLp u),hu.coeFn_toLp,hu.star.coeFn_toLp] with p hp hU hV
  exact hp.trans ((congrArg star hU).trans hV.symm)

lemma actualConjugate_complex_smul (c:ℂ) (u:ActualPDE.L2Space Γ) :
    actualConjugate Γ (c • u)=star c • actualConjugate Γ u := by
  apply Lp.ext
  filter_upwards [actualConjugate_coe Γ (c • u),actualConjugate_coe Γ u,
    Lp.coeFn_smul c u,Lp.coeFn_smul (star c) (actualConjugate Γ u)] with p hp hq hr hs
  rw [hp,hr,hs]
  simp only [Pi.smul_apply,smul_eq_mul]
  rw [hq]
  simpa only [starRingEnd_apply] using map_mul (starRingEnd ℂ) c (u p)

lemma actualConjugate_involutive : Function.Involutive (actualConjugate Γ) := by
  intro u
  apply Lp.ext
  filter_upwards [actualConjugate_coe Γ (actualConjugate Γ u),actualConjugate_coe Γ u] with p hp hq
  rw [hp,hq,star_star]

/-- Product conjugation acts on the actual ordered graph pair. -/
def actualPairConjugate : (ActualPDE.L2Space Γ×ActualPDE.L2Space Γ)→L[ℝ]
    (ActualPDE.L2Space Γ×ActualPDE.L2Space Γ) :=
  ((actualConjugate Γ).comp (ContinuousLinearMap.fst ℝ _ _)).prod
    ((actualConjugate Γ).comp (ContinuousLinearMap.snd ℝ _ _))

lemma actualPairConjugate_apply (p:ActualPDE.L2Space Γ×ActualPDE.L2Space Γ) :
    actualPairConjugate Γ p=(actualConjugate Γ p.1,actualConjugate Γ p.2) := rfl

lemma actualPairConjugate_complex_smul (c:ℂ) (p:ActualPDE.L2Space Γ×ActualPDE.L2Space Γ) :
    actualPairConjugate Γ (c • p)=star c • actualPairConjugate Γ p := by
  apply Prod.ext <;> exact actualConjugate_complex_smul Γ c _
end WP.V5.Spectral.ActualConjugation
