import Papers.WP.Proof.AlgebraicGeometry.ActualComplexLocalChartPointLimit
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Analytic.Uniqueness

/-! A nonempty principal Zariski open meets every analytic coordinate neighborhood. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale

variable {d : ℕ}

private theorem eval_analytic (p : MvPolynomial (Fin d) ℂ) :
    AnalyticOnNhd ℂ (fun z : Model d => MvPolynomial.eval z p) Set.univ := by
  intro x _
  induction p using MvPolynomial.induction_on with
  | C r =>
    simp only [MvPolynomial.eval_C]
    exact analyticAt_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul ((ContinuousLinearMap.proj i : Model d →L[ℂ] ℂ).analyticAt _)

theorem eval_dense {p : MvPolynomial (Fin d) ℂ} (hp : p ≠ 0) :
    Dense {z : Model d | MvPolynomial.eval z p ≠ 0} := by
  apply dense_iff_inter_open.mpr
  rintro U ho ⟨x,hx⟩
  by_contra h
  have he : (fun z => MvPolynomial.eval z p) =ᶠ[𝓝 x] fun _ => (0 : ℂ) := by
    filter_upwards [ho.mem_nhds hx] with z hz
    exact Classical.byContradiction fun hn => h ⟨z,hz,hn⟩
  have ht := (eval_analytic p).eq_of_eventuallyEq (fun _ _ => analyticAt_const) he
  exact hp (MvPolynomial.funext fun z => (congrFun ht z).trans (map_zero _).symm)

theorem dense_parameters {V : Set (Space d)} (ho : IsOpen V) (hv : V.Nonempty) :
    Dense {z : Model d | param z (IsLocalRing.closedPoint ℂ) ∈ V} := by
  obtain ⟨x,hx⟩ := hv
  obtain ⟨_,⟨p,rfl⟩,hp,hsub⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp
    ho x hx
  have hn : p ≠ 0 := by
    intro he
    subst p
    exact hp (Ideal.zero_mem _)
  refine (eval_dense hn).mono ?_
  intro z hz
  apply hsub
  change MvPolynomial.eval z p ∉ IsLocalRing.maximalIdeal ℂ
  exact (IsLocalRing.notMem_maximalIdeal).mpr (isUnit_iff_ne_zero.mpr hz)

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale
