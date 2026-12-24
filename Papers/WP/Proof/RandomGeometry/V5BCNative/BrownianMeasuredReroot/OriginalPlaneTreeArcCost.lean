import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeArcTrail
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeRepresentatives
import Batteries.Tactic.OpenPrivate

/-! A common contour component supplies an upper bound on the limiting
two-arc cost, for any two representatives in the component. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter WP.V5.Brownian.TangentCoding
open scoped unitInterval Topology ENNReal

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark

open Boltzmann.Width
open private infOn from
  Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.OriginalCodes
open private under from
  Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSuccessorLeg

variable {m : ℕ} (hm : 0 < m) (q : PlaneLabelledTree m) (e z : C(ℝ, ℝ))
local notation "C" => originalPlaneLabelledTreeContour hm q
local notation "L" => FiniteLabelledContour.contour (C)
local notation "P" => finiteCodeProjection 1 e z
local notation "Z" => planeLabelPath hm (scale m) q
local notation "err" => dist (Z) (originalNormalizedRadialUnitPath z) + scale m

theorem slot_le_size (s : I) : (slot m s).val ≤ (L).size := by
  rw [show (L).size = 2 * m from originalPlaneSpatialContour_duration q]
  exact Nat.le_of_lt_succ (slot m s).isLt

private theorem linked_minima (s t : I) (b : ℤ)
    (hs : b ≤ (L).label (vertex hm q s)) (ht : b ≤ (L).label (vertex hm q t))
    (h : linked (L) b (slot m s).val (slot m t).val) (hst : s ≤ t) :
    scale m * b - (err) ≤ max (infOn z (uIcc s.val t.val))
      (infOn z (Icc 0 (min s.val t.val) ∪ Icc (max s.val t.val) 1)) := by
  rcases h.arcs (slot_mono m hst) (slot_le_size hm q t) hs ht with h₁ | h₁
  · apply le_max_of_le_left
    apply under hm q z b _ ⟨s.val, left_mem_uIcc⟩ (uIcc_subset_Icc s.property t.property)
    intro u hu
    rw [uIcc_of_le (show s.val ≤ t.val from hst)] at hu
    exact h₁ _ (slot_mono m (show s ≤ u from hu.1)) (slot_mono m hu.2)
  apply le_max_of_le_right
  rw [min_eq_left (show s.val ≤ t.val from hst), max_eq_right (show s.val ≤ t.val from hst)]
  apply under hm q z b _ ⟨s.val, Or.inl ⟨s.property.1, le_rfl⟩⟩
  · rintro u (hu | hu)
    · exact ⟨hu.1, hu.2.trans s.property.2⟩
    · exact ⟨t.property.1.trans hu.1, hu.2⟩
  intro u hu
  apply h₁ _ (slot_le_size hm q u)
  rcases hu with hu | hu
  · exact Or.inl (slot_mono m hu.2)
  exact Or.inr (slot_mono m hu.1)

private theorem linked_ordered (s t : I) (b : ℤ)
    (hs : b ≤ (L).label (vertex hm q s)) (ht : b ≤ (L).label (vertex hm q t))
    (h : linked (L) b (slot m s).val (slot m t).val) (hst : s ≤ t) :
    dist ((P) s) ((P) t) ≤
      scale m * ((L).label (vertex hm q s) + (L).label (vertex hm q t) - 2 * b : ℤ) +
        4 * (err) := by
  have hD := codeProjection_dist_le (finiteTreeSame 1 e) (finiteCost 1 z)
    (fun _ _ => ENNReal.ofReal_ne_top) s t
  rw [finiteCost, ENNReal.toReal_ofReal (circleLabelCost_nonneg _ z z.continuous _ _)] at hD
  have hs' := (abs_le.mp (slot_label_comparison hm q z s)).1
  have ht' := (abs_le.mp (slot_label_comparison hm q z t)).1
  have hb := linked_minima hm q z s t b hs ht h hst
  apply hD.trans
  unfold circleLabelCost vertex
  push_cast
  linarith only [hs', ht', hb]

theorem linked_dist (s t : I) (b : ℤ)
    (hs : b ≤ (L).label (vertex hm q s)) (ht : b ≤ (L).label (vertex hm q t))
    (h : linked (L) b (slot m s).val (slot m t).val) :
    dist ((P) s) ((P) t) ≤
      scale m * ((L).label (vertex hm q s) + (L).label (vertex hm q t) - 2 * b : ℤ) +
        4 * (err) := by
  rcases le_total s t with h' | h'
  · exact linked_ordered hm q e z s t b hs ht h h'
  rw [dist_comm, add_comm ((L).label _)]
  exact linked_ordered hm q e z t s b ht hs h.symm h'

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark
