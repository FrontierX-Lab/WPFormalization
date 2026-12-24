import Papers.WP.Proof.Spectral.Huang.FullMultiplicity.Transport
import Papers.WP.Proof.Spectral.CriticalMatching.FiniteEigenspaceDimension

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.Spectral.FullMultiplicity
open Set MeasureTheory WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Joint
open WP.V5.Task2.CriticalMoving.PartialSpectral WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.CriticalMatching WP.V5.Spectral.ActualDomination
open scoped UpperHalfPlane MatrixGroups ENNReal
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G}
  (A:HuangCarrierGeometry G H)(S:SpectralGeometry H)(RH:HuangSpectralRealization G H A S)
  (B:SourceBundle A.ambient A.complete_domain)(W:ClassicalWPSource B)
  (hGraph:SourceGraphCertificates W)
include RH

/-- Finiteness is derived from the genuine finite RH family via the proved
complex-linear equivalence, before any use of finrank for multiplicity. -/
lemma actual_eigenspace_finite (g n:ℕ)(hs:WP.Stable g n)
    (X:G.Moduli g n (fun _=>0))(ell:ℝ)(hpos:0 < ell)(hquarter:ell < 1/4) :
    FiniteDimensional ℂ (eigenspace
      (ActualOperator.laplacian (sourceLift W g n hs X).group (hGraph g n hs X)) ell) := by
  let : Finite (ExactIndex S X ell):=exactIndex_finite A S RH X ell hquarter
  let : FiniteDimensional ℂ (Submodule.span ℂ (range (exactVector A S RH X ell))):=
    FiniteDimensional.span_of_finite ℂ (finite_range _)
  let e:=actualEigenspaceEquiv A S RH B W hGraph g n hs X ell hpos hquarter
  exact FiniteDimensional.of_injective e.toLinearMap e.injective

/-- Exact full multiplicity for every positive subquarter energy on the
SAME literal closed operator, including residual modes. -/
theorem actual_multiplicity_eq_exact_count (g n:ℕ)(hs:WP.Stable g n)
    (X:G.Moduli g n (fun _=>0))(ell:ℝ)(hpos:0 < ell)(hquarter:ell < 1/4) :
    PartialSpectral.multiplicity
      (ActualOperator.laplacian (sourceLift W g n hs X).group (hGraph g n hs X)) ell=
      (Nat.card (ExactIndex S X ell):ENNReal) := by
  let : FiniteDimensional ℂ (eigenspace
      (ActualOperator.laplacian (sourceLift W g n hs X).group (hGraph g n hs X)) ell):=
    actual_eigenspace_finite A S RH B W hGraph g n hs X ell hpos hquarter
  rw [PartialSpectral.multiplicity,extendedDimension_eq_finrank,
    actual_eigenspace_finrank_eq_exact_count A S RH B W hGraph g n hs X ell hpos hquarter]

end WP.V5.Spectral.FullMultiplicity
