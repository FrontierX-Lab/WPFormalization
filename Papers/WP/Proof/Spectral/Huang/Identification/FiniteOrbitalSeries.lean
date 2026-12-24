import Papers.WP.Proof.Spectral.Huang.Simple.OrbitalFiniteCoefficientError
import Papers.WP.Proof.Spectral.Huang.Polynomial.ActualLimitCoefficients

noncomputable section
universe u v w
namespace WP.V5.Spectral.CoefficientIdentification
open WP WP.External RetainedProof CriticalCountProof Finset

def finiteOrbitalSeries {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    {H:HyperbolicCurveGeometry.{u,v,w} G}(A:HuangCarrierGeometry G H)
    (n R:ℕ)(f:ℝ→ℝ)(T:ℝ)(j:ℕ) : ℝ :=
  if j=0 then huangLeadingOrbital f else actualFiniteOrbitalCoefficient G A n R j f T

def limitOrbitalSeries {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    (H:HyperbolicCurveGeometry.{u,v,w} G)(n:ℕ)(f:ℝ→ℝ)(j:ℕ) : ℝ :=
  if j=0 then huangLeadingOrbital f else actualLimitCoefficients G H j n f

lemma real_series_range_sum (a:ℕ→ℝ)(ω x:ℝ)(R:ℕ) :
    (∑j∈range (R+1),(if j=0 then ω else a j)/x^j)=ω+∑j∈Icc 1 R,a j/x^j := by
  have hs:range (R+1)=insert 0 (Icc 1 R):=by ext j;simp only [mem_range,mem_insert,mem_Icc];omega
  rw [hs,sum_insert (by simp)]
  simp only [pow_zero,div_one]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [ite_eq_right (show j≠0 by have h:=(mem_Icc.mp hj).1;omega)]

lemma finite_orbital_series_sum {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    {H:HyperbolicCurveGeometry.{u,v,w} G}(A:HuangCarrierGeometry G H)(n R:ℕ)(f:ℝ→ℝ)(T x:ℝ) :
    (∑j∈range (R+1),finiteOrbitalSeries G A n R f T j/x^j)=
      huangLeadingOrbital f+∑j∈Icc 1 R,actualFiniteOrbitalCoefficient G A n R j f T/x^j :=
  real_series_range_sum _ _ _ _

lemma limit_orbital_series_sum {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    (H:HyperbolicCurveGeometry.{u,v,w} G)(n R:ℕ)(f:ℝ→ℝ)(x:ℝ) :
    (∑j∈range (R+1),limitOrbitalSeries G H n f j/x^j)=
      huangLeadingOrbital f+∑j∈Icc 1 R,actualLimitCoefficients G H j n f/x^j :=
  real_series_range_sum _ _ _ _

end WP.V5.Spectral.CoefficientIdentification
