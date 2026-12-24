import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualLowerFlatnessConnection
import Papers.WP.Proof.Analysis.Painleve.GIKM.AdjacentPIIdentification
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! The original lower connection is constant on the full regular locus of
each actual indexed solution. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveLowerActual

open Set
open PainleveKapaevActual PainleveAdjacentActual
open scoped Matrix.Norms.Elementwise

lemma actualKapaevY_meromorphic (k : ℤ) : MeromorphicNFOn (actualKapaevY k) univ := by
  intro z _
  have hc : AnalyticAt ℂ (fun w : ℂ => kapaevScale * w) z :=
    analyticAt_const.mul analyticAt_id
  have hm := (family_meromorphic k (mem_univ (kapaevScale * z))).comp_analyticAt hc
  have hs := hm.smul_const (s := kapaevScale ^ 2)
  change MeromorphicNFAt (fun i : ℂ => kapaevScale ^ 2 *
    PainleveGIKMActual.family k (kapaevScale * i)) z
  simpa only [Function.comp_def, Pi.smul_def, smul_eq_mul] using hs

/-- The exceptional set of the literal pullback family is countable, so
the actual regular complex parameter plane is path connected. -/
theorem actualKapaevRegularSet_isPathConnected (k : ℤ) :
    IsPathConnected (actualKapaevRegularSet k) := by
  have hc : (actualKapaevRegularSet k)ᶜ.Countable := by
    have he : {z : ℂ | AnalyticAt ℂ (actualKapaevY k) z} = actualKapaevRegularSet k :=
      Set.ext (actualKapaevY_analytic_iff k)
    simpa only [he, inter_univ] using
      (actualKapaevY_meromorphic k).meromorphicOn.countable_compl_analyticAt_inter
  have hd : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num
  simpa only [compl_compl] using hc.isPathConnected_compl_of_one_lt_rank hd

/-- The same entire normalized frames have one connection over all
regular complex values of the original deformation parameter. -/
theorem actualLowerConnection_eq_of_regular {k : ℤ} {x y : ℂ}
    (hx : x ∈ actualKapaevRegularSet k) (hy : y ∈ actualKapaevRegularSet k) :
    actualLowerConnection k x = actualLowerConnection k y := by
  have hd : DifferentiableOn ℂ (actualLowerConnection k) (actualKapaevRegularSet k) :=
    fun _ hz => (actualLowerConnection_hasDerivAt_zero hz).differentiableAt.differentiableWithinAt
  have he : (actualKapaevRegularSet k).EqOn (deriv (actualLowerConnection k)) 0 :=
    fun _ hz => (actualLowerConnection_hasDerivAt_zero hz).deriv
  exact (actualKapaevRegularSet_isOpen k).is_const_of_deriv_eq_zero
    (actualKapaevRegularSet_isPathConnected k).isConnected.isPreconnected hd he hx hy

theorem actualLowerConnectionEntry_eq_of_regular {k : ℤ} {x y : ℂ}
    (hx : x ∈ actualKapaevRegularSet k) (hy : y ∈ actualKapaevRegularSet k) :
    actualLowerConnectionEntry k x = actualLowerConnectionEntry k y :=
  congrArg (fun M => M 1 0) (actualLowerConnection_eq_of_regular hx hy)

end WP.Analysis.PainleveLowerActual
