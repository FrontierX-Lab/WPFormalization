import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryPath.Corrected
import Mathlib.Probability.Martingale.Basic

/-! The existing Mathlib canonical product history, on complete step states. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Preorder
namespace WP.V5.Brownian.BC.StationaryMartingale
open Common SpineKernel StationaryLabelPair StationaryNoncoboundary StationaryPath

def historyFiltration : Filtration ℕ (inferInstance : MeasurableSpace Trajectory) :=
  Filtration.piLE

lemma historyFiltration_eq (n : ℕ) :
    historyFiltration n=MeasurableSpace.comap (frestrictLe n : Trajectory → (Finset.Iic n → SpineStep)) inferInstance :=
  Filtration.piLE_eq_comap_frestrictLe n

lemma measurable_eval_history (n i : ℕ) (hi : i≤n) :
    Measurable[historyFiltration n] (fun ω : Trajectory => ω i) := by
  rw [historyFiltration_eq]
  have hE : Measurable (fun p : Finset.Iic n → SpineStep => p ⟨i,Finset.mem_Iic.mpr hi⟩) :=
    measurable_pi_apply _
  exact hE.comp (comap_measurable (frestrictLe n : Trajectory → (Finset.Iic n → SpineStep)))

lemma measurable_pathIncrement_history (g : SpineType → ℝ) (hg : Measurable g)
    (n i : ℕ) (hi : i<n) : Measurable[historyFiltration n] (pathIncrement g i) :=
  (measurable_chainIncrement g hg).comp
    ((measurable_eval_history n i (Nat.le_of_lt hi)).prodMk
      (measurable_eval_history n (i+1) (by omega)))

end WP.V5.Brownian.BC.StationaryMartingale
