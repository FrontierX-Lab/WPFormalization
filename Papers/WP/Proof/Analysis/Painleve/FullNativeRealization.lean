import Papers.WP.Proof.Analysis.Painleve.FullNativeSector
import Papers.WP.Proof.Analysis.Painleve.RotatedNativeGlobalRealization

noncomputable section
namespace WP.Analysis.PainleveGIKMActual
open Set Filter Complex PainleveBorel
open scoped Topology

/-- One actual globally canonical meromorphic PI solution realizes the full
upper-ray Borel-Laplace sum on its genuine rotated logarithm branch. -/
theorem exists_full_native_realization :
    ∃u : ℂ → ℂ,MeromorphicNFOn u univ ∧
      (∀z,AnalyticAt ℂ u z→deriv (deriv u) z=6*u z^2-6*z) ∧
      EqOn (PainleveRotatedNative.nativeTransform quarterBranch u)
        (gluedNativeLaplace 1) (nativeLaplaceUnion 1) := by
  obtain ⟨x,hx⟩ := nativeLaplaceUnion_nonempty (by norm_num : |(1:ℝ)|=1)
  apply PainleveRotatedNative.exists_global_pi_realizing_native (nativeLaplaceUnion_open 1)
    (nativeLaplaceUnion_preconnected (by norm_num)) hx
    (fun _ hz => nativeLaplaceUnion_quarterBranch_slit hz)
    (gluedNativeLaplace_analytic (by norm_num))
  intro z hz
  exact gluedNativeLaplace_ode (by norm_num) hz

noncomputable def baseSolution : ℂ → ℂ := Classical.choose exists_full_native_realization

lemma baseSolution_meromorphic : MeromorphicNFOn baseSolution univ :=
  (Classical.choose_spec exists_full_native_realization).1

lemma baseSolution_ode (z : ℂ) (hz : AnalyticAt ℂ baseSolution z) :
    deriv (deriv baseSolution) z=6*baseSolution z^2-6*z :=
  (Classical.choose_spec exists_full_native_realization).2.1 z hz

lemma baseSolution_native_eq :
    EqOn (PainleveRotatedNative.nativeTransform quarterBranch baseSolution)
      (gluedNativeLaplace 1) (nativeLaplaceUnion 1) :=
  (Classical.choose_spec exists_full_native_realization).2.2

lemma baseSolution_analytic_at_coordinate {x : ℂ} (hx : x∈nativeLaplaceUnion 1) :
    AnalyticAt ℂ baseSolution (PainleveRotatedNative.coordinate quarterBranch x) := by
  have hs := nativeLaplaceUnion_quarterBranch_slit hx
  apply PainleveRotatedNative.nativeTransform_analytic_recovers _ x
    (PainleveRotatedNative.slit_input_ne_zero hs) hs
  apply (gluedNativeLaplace_analytic (by norm_num : |(1:ℝ)|=1) x hx).congr
  filter_upwards [(nativeLaplaceUnion_open 1).mem_nhds hx] with z hz
  exact (baseSolution_native_eq hz).symm

lemma baseSolution_reconstruct {x : ℂ} (hx : x∈nativeLaplaceUnion 1) :
    baseSolution (PainleveRotatedNative.coordinate quarterBranch x)=
      (gluedNativeLaplace 1 x+1-4/(25*x^2))*PainleveRotatedNative.fifthRoot quarterBranch x^2 := by
  rw [←PainleveRotatedNative.nativeTransform_reconstruct baseSolution x,baseSolution_native_eq hx]

end WP.Analysis.PainleveGIKMActual
