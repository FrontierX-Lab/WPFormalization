import Papers.WP.Proof.RandomGeometry.SphereAnnularFirstMean.Scalar
import Papers.WP.Proof.Geometry.PositivePlanarFirstMoment.PhysicalKernel

/-! Genuine polynomial regularity of the same original scalar kernel on
nonnegative physical lengths. No measurability or finite-mean field is added. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory
open scoped Classical BigOperators Topology
universe u v
namespace WP.V5.Stage1.SphereMean
open WP.External WP.Task2.CoefficientsWindows
open WP.V5.Stage1.BoundaryGraph
variable {P:WP.PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)

/-- Literal polynomial extension of the stable cap coefficient. It is
used only as a regularity witness; the kernel remains the actual WP kernel. -/
def capCoefficientPolynomial (P:WP.PsiTheory)(m:ℕ)(L:ℝ):ℝ:=
  if WP.Stable 0 (1+m) then
    boundaryVolumeModel P 0 (1+m) (extendBoundaryLengths (1+m) (fun _:Fin 1=>L))/
      ((2*Real.pi^2)^(WP.dimension 0 (1+m))*(m.factorial:ℝ))
  else 0

def sphereKernelPolynomial (P:WP.PsiTheory)(n:ℕ)(L:ℝ):ℝ:=
  (1/2:ℝ)*(2*Real.pi^2)^(n-4)*(n.factorial:ℝ)*
    ∑p∈Finset.HasAntidiagonal.antidiagonal n,capCoefficientPolynomial P p.1 L*capCoefficientPolynomial P p.2 L

lemma capCoefficientPolynomial_continuous (m:ℕ):
    Continuous (capCoefficientPolynomial P m):=by
  have he:Continuous (fun L:ℝ=>extendBoundaryLengths (1+m) (fun _:Fin 1=>L)):=by
    apply continuous_pi
    intro i
    change Continuous (fun L:ℝ=>if i.val<1 then L else 0)
    split_ifs <;> fun_prop
  unfold capCoefficientPolynomial
  split_ifs
  · unfold boundaryVolumeModel
    fun_prop
  · fun_prop

lemma sphereKernelPolynomial_continuous (n:ℕ):
    Continuous (sphereKernelPolynomial P n):=by
  unfold sphereKernelPolynomial
  exact continuous_const.mul (continuous_finsetSum _ (fun p _=>
    (capCoefficientPolynomial_continuous p.1).mul (capCoefficientPolynomial_continuous p.2)))

lemma capCoefficientPolynomial_eq_actual (m:ℕ)(L:ℝ)(hL:0 ≤ L):
    capCoefficientPolynomial P m L=boundaryCoefficient P G 0 1 (fun _=>L) m:=by
  change (if WP.Stable 0 (1+m) then _ else 0)=
    (if WP.Stable 0 (1+m) then _ else 0)
  split_ifs with hs
  · rw [WP.Geometry.wpVolume_eq_boundaryVolumeModel P G 0 (1+m) _ hs]
    intro i
    change 0 ≤ if i.val<1 then L else 0
    split_ifs <;> positivity
  · rfl

lemma sphereKernelPolynomial_eq_actual (n:ℕ)(L:ℝ)(hL:0 ≤ L):
    sphereKernelPolynomial P n L=sphereSimpleKernel G n L:=by
  change _=(1/2:ℝ)*(2*Real.pi^2)^(n-4)*(n.factorial:ℝ)*
    PowerSeries.coeff n (boundarySeries P G 0 1 (fun _=>L)*boundarySeries P G 0 1 (fun _=>L))
  rw [PowerSeries.coeff_mul]
  dsimp only [sphereKernelPolynomial]
  apply congrArg (fun x:ℝ=>(1/2:ℝ)*(2*Real.pi^2)^(n-4)*(n.factorial:ℝ)*x)
  apply Finset.sum_congr rfl
  intro p _hp
  rw [capCoefficientPolynomial_eq_actual G p.1 L hL,capCoefficientPolynomial_eq_actual G p.2 L hL]
  change _=PowerSeries.coeff p.1 (PowerSeries.mk (boundaryCoefficient P G 0 1 (fun _=>L)))*
    PowerSeries.coeff p.2 (PowerSeries.mk (boundaryCoefficient P G 0 1 (fun _=>L)))
  simp only [PowerSeries.coeff_mk]


/-- The kernel is nonnegative because every coefficient is an actual
nonnegative WP volume, with unstable coefficients literally zero. -/
theorem sphereSimpleKernel_nonneg (n:ℕ)(L:ℝ):0 ≤ sphereSimpleKernel G n L:=by
  have hcap(m:ℕ):0 ≤ PowerSeries.coeff m (boundarySeries P G 0 1 (fun _=>L)):=by
    change 0 ≤ PowerSeries.coeff m (PowerSeries.mk (boundaryCoefficient P G 0 1 (fun _=>L)))
    rw [PowerSeries.coeff_mk]
    change 0 ≤ if WP.Stable 0 (1+m) then
      wpVolume G 0 (1+m) (extendBoundaryLengths (1+m) (fun _:Fin 1=>L))/
        ((2*Real.pi^2)^(WP.dimension 0 (1+m))*(m.factorial:ℝ)) else 0
    split_ifs
    · exact div_nonneg ENNReal.toReal_nonneg (by positivity)
    · exact le_rfl
  change 0 ≤ (1/2:ℝ)*(2*Real.pi^2)^(n-4)*(n.factorial:ℝ)*_
  apply mul_nonneg (by positivity)
  rw [PowerSeries.coeff_mul]
  exact Finset.sum_nonneg fun p _=>mul_nonneg (hcap p.1) (hcap p.2)

/-- The actual density is continuous on every original nonnegative box. -/
theorem sphereSimpleDensity_continuousOn (n:ℕ)(R:ℝ):
    ContinuousOn (sphereSimpleDensity G n) (Icc (0:ℝ) R):=by
  have hh:Continuous (fun L:ℝ=>sphereKernelPolynomial P n L/cuspVolume G 0 n/(n:ℝ)):=
    ((sphereKernelPolynomial_continuous n).div_const _).div_const _
  apply hh.continuousOn.congr
  intro L hL
  dsimp only [sphereSimpleDensity]
  rw [sphereKernelPolynomial_eq_actual G n L hL.1]

end WP.V5.Stage1.SphereMean
