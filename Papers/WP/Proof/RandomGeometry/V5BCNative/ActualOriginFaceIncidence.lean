import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginPositiveOrbits
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginOppositeContact

/-! Distinct physical supporting faces share a genuine physical side
whenever their hulls meet at a finite point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open WP.Geometry.EuclideanConvexFan

namespace WP.V5.Brownian.BC

set_option maxHeartbeats 1600000 in
-- Equality of two actual affine planes at two distinct ideal sites fixes the whole physical chord.
/-- Distinct original support faces with a common finite point share just
one physical chord, and the point is strictly inside its two ideal endpoints. -/
theorem actual_origin_distinct_support_faces_meet_open_side
    (W : ℂ → ℝ) (a b c d e f : ℝ)
    (hA : ∀ u : ℂ, ‖u‖ = 1 → W u ≤ a + b * u.re + c * u.im)
    (hB : ∀ u : ℂ, ‖u‖ = 1 → W u ≤ d + e * u.re + f * u.im)
    (q : ℂ) (hq : ‖q‖ < 1) :
    let A (u : ℂ) := a + b * u.re + c * u.im
    let B (u : ℂ) := d + e * u.re + f * u.im
    let C := {u | ‖u‖ = 1 ∧ W u = A u}
    let D := {u | ‖u‖ = 1 ∧ W u = B u}
    A ≠ B → q ∈ convexHull ℝ C → q ∈ convexHull ℝ D →
    ∃ x y : ℂ, x ≠ y ∧ x ∈ C ∩ D ∧ y ∈ C ∩ D ∧ C ∩ D = ({x,y} : Set ℂ) ∧
      convexHull ℝ C ∩ convexHull ℝ D = segment ℝ x y ∧ q ∈ openSegment ℝ x y := by
  intro A B C D hNe hqC hqD
  let U := C ∩ D
  have hInter : convexHull ℝ C ∩ convexHull ℝ D = convexHull ℝ U :=
    actual_origin_boundary_contact_hulls_inter W a b c d e f hA hB
  have hqU : q ∈ convexHull ℝ U :=
    hInter ▸ (show q ∈ convexHull ℝ C ∩ convexHull ℝ D from ⟨hqC,hqD⟩)
  obtain ⟨x,hx⟩ := convexHull_nonempty_iff.mp (show (convexHull ℝ U).Nonempty from ⟨q,hqU⟩)
  have hxN : ‖x‖ = 1 := hx.1.1
  have hNext : ∃ y ∈ U, y ≠ x := by
    by_contra! h
    have hSub : U ⊆ {x} := fun u hu => h u hu
    have he := (convexHull_mono hSub) hqU
    rw [convexHull_singleton] at he
    have hqx : q = x := he
    exact hq.ne (hqx.symm ▸ hxN)
  obtain ⟨y,hy,hyx⟩ := hNext
  have hyN : ‖y‖ = 1 := hy.1.1
  have hDiff (u : ℂ) (hu : u ∈ U) :
      (a-d) + (b-e) * u.re + (c-f) * u.im = 0 := by
    have h := hu.1.2.symm.trans hu.2.2
    change a + b * u.re + c * u.im = d + e * u.re + f * u.im at h
    linarith only [h]
  obtain ⟨t,ht⟩ := actual_origin_affine_difference_on_side x y hyx.symm
    (a-d) (b-e) (c-f) (hDiff x hx) (hDiff y hy)
  have htN : t ≠ 0 := by
    intro he
    apply hNe
    funext u
    have h := ht u
    rw [he,zero_mul] at h
    change a + b * u.re + c * u.im = d + e * u.re + f * u.im
    linarith only [h]
  have hPair : U = ({x,y} : Set ℂ) := by
    ext u
    constructor
    · intro hu
      have he := ht u
      rw [hDiff u hu] at he
      have hj : orient x y u = 0 := (mul_eq_zero.mp he.symm).resolve_left htN
      exact mem_insert_iff.mpr (originKlein_ideal_point_on_line hxN hyN hu.1.1 hyx.symm hj)
    · rintro (rfl | rfl)
      · exact hx
      · exact hy
  have hSeam : convexHull ℝ C ∩ convexHull ℝ D = segment ℝ x y := by
    rw [hInter,hPair,convexHull_pair]
  have hqS : q ∈ segment ℝ x y := hSeam ▸ ⟨hqC,hqD⟩
  obtain ⟨α,β,hα,hβ,hSum,hEq⟩ := hqS
  have hαp : 0 < α := by
    apply lt_of_le_of_ne hα
    intro h
    have hβ' : β = 1 := by linarith only [hSum,h]
    rw [←h,hβ',zero_smul,one_smul,zero_add] at hEq
    exact hq.ne (hEq ▸ hyN)
  have hβp : 0 < β := by
    apply lt_of_le_of_ne hβ
    intro h
    have hα' : α = 1 := by linarith only [hSum,h]
    rw [←h,hα',zero_smul,one_smul,add_zero] at hEq
    exact hq.ne (hEq ▸ hxN)
  exact ⟨x,y,hyx.symm,hx,hy,hPair,hSeam,α,β,hαp,hβp,hSum,hEq⟩

set_option maxHeartbeats 1800000 in
-- A common finite chord is a supporting line of each original convex contact hull.
/-- The genuine interior of one original support face is disjoint from
the entire hull of every distinct original support face. -/
theorem actual_origin_distinct_support_face_interior_disjoint
    (W : ℂ → ℝ) (a b c d e f : ℝ)
    (hA : ∀ u : ℂ, ‖u‖ = 1 → W u ≤ a + b * u.re + c * u.im)
    (hB : ∀ u : ℂ, ‖u‖ = 1 → W u ≤ d + e * u.re + f * u.im) :
    let A (u : ℂ) := a + b * u.re + c * u.im
    let B (u : ℂ) := d + e * u.re + f * u.im
    let C := {u | ‖u‖ = 1 ∧ W u = A u}
    let D := {u | ‖u‖ = 1 ∧ W u = B u}
    A ≠ B → Disjoint (interior (convexHull ℝ C)) (convexHull ℝ D) := by
  intro A B C D hNe
  apply Set.disjoint_left.mpr
  intro q hqI hqD
  have hqC := interior_subset hqI
  have hDisk : convexHull ℝ C ⊆ closedBall (0 : ℂ) 1 :=
    convexHull_min (fun u hu => by simpa only [mem_closedBall,dist_zero_right] using hu.1.le)
      (convex_closedBall _ _)
  have hq : ‖q‖ < 1 := by
    have h := interior_mono hDisk hqI
    simpa only [interior_closedBall',mem_ball,dist_zero_right] using h
  obtain ⟨x,y,hxy,hx,hy,_,_,hqSide⟩ :=
    actual_origin_distinct_support_faces_meet_open_side W a b c d e f hA hB q hq hNe hqC hqD
  have hDiff (u : ℂ) (hu : u ∈ C ∩ D) :
      (d-a) + (e-b)*u.re + (f-c)*u.im = 0 := by
    have h := hu.1.2.symm.trans hu.2.2
    change a + b * u.re + c * u.im = d + e * u.re + f * u.im at h
    linarith only [h]
  obtain ⟨t,ht⟩ := actual_origin_affine_difference_on_side x y hxy
    (d-a) (e-b) (f-c) (hDiff x hx) (hDiff y hy)
  have htN : t ≠ 0 := by
    intro h
    apply hNe
    funext u
    have he := ht u
    rw [h,zero_mul] at he
    change a + b * u.re + c * u.im = d + e * u.re + f * u.im
    linarith only [he]
  have hHalf (u : ℂ) (hu : u ∈ C) : 0 ≤ t * orient x y u := by
    have h₁ := hB u hu.1
    have h₂ := hu.2
    have h₃ := ht u
    change W u = a + b * u.re + c * u.im at h₂
    linarith only [h₁,h₂,h₃]
  have hz : orient x y q = 0 := by
    obtain ⟨α,β,hα,hβ,hSum,rfl⟩ := hqSide
    rw [orient_combo _ _ _ _ _ _ hSum,orient_self_left,orient_self_right,mul_zero,mul_zero,zero_add]
  rcases lt_or_gt_of_ne htN with hNeg | hPos
  · have hC (u : ℂ) (hu : u ∈ C) : 0 ≤ orient y x u := by
      rw [orient_reverse]
      by_contra! h
      exact (hHalf u hu).not_gt (mul_neg_of_neg_of_pos hNeg (neg_lt_zero.mp h))
    have hU : convexHull ℝ C ⊆ {u | 0 ≤ orient y x u} := convexHull_orient_nonneg _ _ _ hC
    have hSign := interior_orient_pos y x q hxy.symm (interior_mono hU hqI)
    rw [orient_reverse,hz,neg_zero] at hSign
    exact lt_irrefl _ hSign
  · have hC (u : ℂ) (hu : u ∈ C) : 0 ≤ orient x y u :=
      nonneg_of_mul_nonneg_right (hHalf u hu) hPos
    have hU : convexHull ℝ C ⊆ {u | 0 ≤ orient x y u} := convexHull_orient_nonneg _ _ _ hC
    exact (interior_orient_pos x y q hxy (interior_mono hU hqI)).ne' hz

end WP.V5.Brownian.BC
