import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeWidthScale
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeWidthCut
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeVisibleMass

/-! A finite, bounded-size family of trees with a definite crossing cost. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
open Visibility

def wall (K R : ℕ) (x : ℤ) (t : Forest) : Prop :=
  0 < t.numNodes ∧ t.numNodes ≤ cutoff K R ^ 2 ∧
    -(100 * (height K R : ℤ)) < floorLabel t 0 ∧ floorLabel t 0 < -x - 3 * R ∧
    blocked x R t

theorem count_rich {K R : ℕ} {x : ℤ} (hK : 0 < K) (hx : 16 * (K : ℤ) * R ≤ x)
    {t : Forest} (ht : rich (height K R) R x t) :
    4 * threshold K R ≤ visible (height K R) R t x := by
  have hx' : 16 * (K : ℝ) * R ≤ x := by exact_mod_cast hx
  have hk' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hm : 8 * (K : ℝ) * R ≤ (x : ℝ) - R :=
    by nlinarith [Nat.cast_nonneg (α := ℝ) R]
  have hs := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm 2)
    (sq_nonneg (R : ℝ))
  have he : ((4 * threshold K R : ℕ) : ℝ) ≤ level R x := by
    unfold threshold level
    push_cast
    linarith only [hs]
  exact_mod_cast (he.trans ht.le)

theorem obstructs {K R : ℕ} {x : ℤ} (hK : 0 < K) (hR : 0 < R)
    (hx : 16 * (K : ℤ) * R ≤ x) {t : Forest} (ht : rich (height K R) R x t)
    (hs : t.numNodes ≤ cutoff K R ^ 2) (hd : -(100 * (height K R : ℤ)) < floorLabel t 0)
    (hb : ¬huge R (threshold K R) t) : wall K R x t := by
  have hi := count_rich hK hx ht
  have hm : 0 < t.numNodes := by
    cases t with
    | nil =>
      have hp : 0 < threshold K R := by unfold threshold; positivity
      rw [visible] at hi
      split at hi <;> omega
    | node i l r => simp [BinaryTree.numNodes]
  refine ⟨hm, hs, hd, ?_⟩
  obtain ⟨⟨n, q⟩, rfl⟩ := originalForest_surj t
  change 0 < (originalPlaneSpatialTree q).numNodes at hm
  rw [original_size] at hm
  exact blocked_of_visible hm q hR hi (fun h => hb ((huge_iff R _ n q).mpr h))

theorem deep_cost {H : ℕ} (hh : 0 < H) (F : Finset Forest)
    (hF : ∀ t ∈ F, floorLabel t 0 ≤ -(100 * (H : ℤ))) :
    (∑ t ∈ F, treeWeight t) ≤ 1 / (2000 * (H : ℝ) ^ 2) := by
  have hH : (0 : ℝ) < H := by exact_mod_cast hh
  have h (t : Forest) (ht : t ∈ F) :
      treeWeight t = if floorLabel t (100 * H) ≤ 0 then treeWeight t else 0 := by
    have hf := floor_shift t 0 (100 * H)
    rw [zero_add] at hf
    rw [hf, ite_eq_left (by have := hF t ht; omega)]
  have ha := hit_mass (100 * H)
  rw [Finset.sum_congr rfl h]
  refine le_trans (b := hitMass (100 * H)) ?_ ?_
  · rw [← ha.tsum_eq]
    exact ha.summable.sum_le_tsum _ fun t _ =>
      by split <;> first | exact (treeWeight_pos t).le | exact le_rfl
  · rw [hit_formula (by omega)]
    push_cast
    field_simp
    nlinarith

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
