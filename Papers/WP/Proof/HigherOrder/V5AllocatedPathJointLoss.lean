import Papers.WP.Proof.HigherOrder.V5ExponentialPathRescaling
import Papers.WP.Proof.HigherOrder.V5SingleWeightShift

noncomputable section
namespace WP.HigherOrder.V5
open Set WP.V5.Task2.HigherOrder WP.V5.Task2.HigherOrder.Remaining WP.V5.Task2.HigherOrder.Remaining2

lemma allocated_nonseparating_joint_scale_loss (M p j i1 i2 k : ℕ) (a : ℝ)
    (hM : 2 ≤ M) (ha : 0 < a) (hj : 1 ≤ j) (horder : i1+k ≤ j) :
    (pathWeight M p j a+1)^i1*pathWeight M p j a^i2*(pathWeight M p j a+1)^k ≤
      pathWeight M p j a^(i1+i2+k)*Real.exp (a/(M:ℝ)) := by
  have hMp : (0:ℝ) < M := by exact_mod_cast (show 0<M by omega)
  have hZ : 0 ≤ pathWeight M p j a := by unfold pathWeight;positivity
  have he := parent_add_one_pow_bound (M := (M:ℝ)) (a := a) (p := p) (j := j) (k := i1+k)
    hMp ha hj horder
  change (pathWeight M p j a+1)^(i1+k) ≤ pathWeight M p j a^(i1+k)*Real.exp (a/(M:ℝ)) at he
  calc
    _ = (pathWeight M p j a+1)^(i1+k)*pathWeight M p j a^i2 := by rw [pow_add];ring
    _ ≤ (pathWeight M p j a^(i1+k)*Real.exp (a/(M:ℝ)))*pathWeight M p j a^i2 :=
      mul_le_mul_of_nonneg_right he (pow_nonneg hZ _)
    _ = _ := by rw [pow_add,pow_add,pow_add];ring

end WP.HigherOrder.V5
