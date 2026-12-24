import Papers.WP.Proof.HigherOrder.V5StrictFiniteDataStage
import Papers.WP.Proof.HigherOrder.V5StrictStratificationDefinitions
noncomputable section
namespace WP.HigherOrder.V5.StrictFiniteData
open WP.HigherOrder.KernelFiniteData WP.HigherOrder.JointBoundary WP.V5.Task2.HigherOrder.Repr

def inclusivePattern {p K : ℕ} (hK : 1≤K)
    (σ : Fin p → Option (Fin (boundaryCutoff K))) :
    Fin p → Option (Fin (strictCutoff K+1)) :=
  fun i => (σ i).map (Fin.cast (strictCutoff_add_one hK).symm)

lemma inclusivePattern_actual {p K : ℕ} (hK : 1≤K) (d : Fin p → ℕ) :
    inclusivePattern hK (strictThresholdPattern (boundaryCutoff K) d) =
      classify p (strictCutoff K) d := by
  funext i
  have hb := strictCutoff_add_one hK
  by_cases hd : d i<boundaryCutoff K
  · have hle : d i ≤ strictCutoff K := by omega
    simp only [inclusivePattern,strictThresholdPattern,dite_eq_left hd,Option.map_some,classify,dite_eq_left hle]
    congr 1
  · have hle : ¬ d i ≤ strictCutoff K := by omega
    simp only [inclusivePattern,strictThresholdPattern,dite_eq_right hd,Option.map_none,classify,dite_eq_right hle]

lemma strictThresholdPattern_value {p b : ℕ} (d : Fin p → ℕ) (i : Fin p) (a : Fin b)
    (h : strictThresholdPattern b d i=some a) : d i=a.val := by
  dsimp only [strictThresholdPattern] at h
  split_ifs at h with hi
  · exact congrArg (fun x:Fin b => x.val) (Option.some.inj h)
end WP.HigherOrder.V5.StrictFiniteData
