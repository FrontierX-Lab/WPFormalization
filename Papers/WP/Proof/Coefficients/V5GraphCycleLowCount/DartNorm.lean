import Papers.WP.Proof.Coefficients.V5GraphCycleLowCount.GraphEnergy
import Papers.WP.Proof.Coefficients.V5GraphCycleLowCount.CycleSlots

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.CoefficientsVolume.GraphCycleLowCount
open Finset SimpleGraph Matrix
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma sum_darts_fst (F : V→ℝ) : (∑ d : G.Dart,F d.fst)=∑ v : V,(G.degree v:ℝ)*F v := by
  rw [←sum_fiberwise (univ:Finset G.Dart) (fun d => d.fst) (fun d => F d.fst)]
  apply sum_congr rfl
  intro v _
  have he : (∑ d∈(univ.filter (fun d : G.Dart => d.fst=v)),F d.fst)=
      ∑ d∈(univ.filter (fun d : G.Dart => d.fst=v)),F v := by
    apply sum_congr rfl
    intro d hd
    rw [(mem_filter.mp hd).2]
  rw [he,sum_const,G.dart_fst_fiber_card_eq_degree,nsmul_eq_mul]

lemma contourPullback_norm {r : V} (p : G.Walk r r) [NeZero p.length]
    (hc : ∀ d : G.Dart,p.darts.count d=1) (x : EuclideanSpace ℝ V) :
    ‖contourPullback p x‖^2=∑ v : V,(G.degree v:ℝ)*(x v)^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  change (∑ j : ZMod p.length,‖x (p.getVert j.val)‖^2)=_
  simp only [Real.norm_eq_abs,sq_abs]
  rw [sum_zmod_val p.length (fun i => (x (p.getVert i))^2),
    ←walk_fst_sum_range p (fun v => (x v)^2),contour_sum_darts p hc]
  exact sum_darts_fst (fun v => (x v)^2)

lemma contourPullback_norm_ge [Nontrivial V] (hG : G.Connected) {r : V} (p : G.Walk r r)
    [NeZero p.length] (hc : ∀ d : G.Dart,p.darts.count d=1) (x : EuclideanSpace ℝ V) :
    ‖x‖^2≤‖contourPullback p x‖^2 := by
  rw [contourPullback_norm p hc,EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs,sq_abs]
  apply sum_le_sum
  intro v _
  have hd : 1≤G.degree v :=
    (hG.preconnected.minDegree_pos_of_nontrivial).trans_le (G.minDegree_le_degree v)
  have hdR : (1:ℝ)≤G.degree v := by exact_mod_cast hd
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hdR (sq_nonneg (x v))

end WP.V5.CoefficientsVolume.GraphCycleLowCount
