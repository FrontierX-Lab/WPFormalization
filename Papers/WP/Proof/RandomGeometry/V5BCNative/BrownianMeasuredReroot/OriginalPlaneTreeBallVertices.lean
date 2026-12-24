import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeBallDarts

/-! Relate the mass of any interpolated contour ball to a count of graph
vertices, retaining uniform constants and the one-step discretization cost. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped unitInterval
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann
open Mark

variable {m : ℕ} (hm : 0 < m) (q : PlaneLabelledTree m)
local notation "T" => originalPlaneSpatialTree q
local notation "C" => originalPlaneLabelledTreeContour hm q
local notation "W" => originalPlaneSpatialContour (T) 0
local notation "Rank" => PlaneSpatialRank (T) 0

def ballSet (x : PlaneTreePoint q) (r : ℝ) : Finset (Fin (m + 2)) :=
  Finset.univ.filter fun i => pointDist hm q x (pointIndexEquiv hm q i) < r

def ballCount (x : PlaneTreePoint q) (r : ℝ) := (ballSet hm q x r).card

private theorem corner_count (x : PlaneTreePoint q) (r : ℝ) :
    (∑ i : Rank, if pointDist hm q x (some ((C).vertex i)) < r then 1 else 0 : ℕ) ≤
      2 * ballCount hm q x (r + 3 * scale m) := by
  let S := Finset.univ.filter fun i : Rank => pointDist hm q x (some ((C).vertex i)) < r
  let A := ballSet hm q x (r + 3 * scale m)
  let E := Equiv.prodCongr (pointIndexEquiv hm q).symm (Equiv.refl Bool)
  let f := E ∘ slotChild hm q
  have hf : Set.MapsTo f S (A ×ˢ (Finset.univ : Finset Bool) : Finset (Fin (m + 2) × Bool)) := by
    intro i hi
    have h := (Finset.mem_filter.mp hi).2
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
    change pointDist hm q x (pointIndexEquiv hm q
      ((pointIndexEquiv hm q).symm (slotChild hm q i).1)) < r + 3 * scale m
    rw [Equiv.apply_symm_apply]
    exact (pointDist_triangle _ _ _ _ _).trans_lt (add_lt_add_of_lt_of_le h
      (slotChild_dist hm q i))
  have hd : Function.Injective f := E.injective.comp (slotChild_injective hm q)
  have h := Finset.card_le_card_of_injOn f hf hd.injOn
  rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, Nat.mul_comm] at h
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  exact h

theorem mass_le_ballCount (s : I) (r : ℝ) :
    let x := some ((C).contour.corner (slot m s).val)
    (volume : Measure I).real {t | distancePath hm q (s, t) < r} ≤
      (ballCount hm q x (r + 9 * scale m) : ℝ) / m := by
  intro x
  let P (i : Rank) := pointDist hm q x (some ((C).vertex i)) < r + 6 * scale m
  have he : (W).length = 2 * m := originalPlaneSpatialContour_duration q
  have hlen : 0 < (W).length := by omega
  refine le_trans (slots_cover hlen P ?_) ?_
  · intro t ht _ i hi
    have hd := distancePath_error hm q s t
    rw [Real.dist_eq] at hd
    have hz := (abs_le.mp hd).1
    have hi' : (slot m t).val = i.val := by
      change ⌊(((2 * m : ℕ) : ℝ) * t.val)⌋₊ = i.val
      rw [← he]
      exact hi
    change distancePath hm q (s, t) < r at ht
    have hb : slotDistance hm q s t < r + 6 * scale m := by linarith only [hz, ht]
    rw [slotDistance, hi', (C).contour_corner_fin] at hb
    exact hb
  · have hc := corner_count hm q x (r + 6 * scale m)
    rw [show r + 6 * scale m + 3 * scale m = r + 9 * scale m by ring] at hc
    refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)).trans ?_
    rw [he, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
    exact le_of_eq (by field_simp)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann
