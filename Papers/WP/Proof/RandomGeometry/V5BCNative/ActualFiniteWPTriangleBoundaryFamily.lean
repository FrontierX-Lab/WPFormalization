import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPKleinSideTranslation

/-! Independently prescribed actual side shifts paste on the compact model triangle. -/

noncomputable section

open Set Metric
open _root_.Topology

namespace WP.V5.Brownian.BC

local notation "Hull" => actualFiniteWPStandardKleinHull
local notation "Side" => actualFiniteWPStandardKleinSide
local notation "Shift" => actualFiniteWPKleinSideTranslation
local notation "Boundary" => frontier Hull
local notation "Disk" => closedBall (0 : ℂ) 1

private theorem side_subset_boundary (j : Fin 3) : Side j ⊆ Boundary := by
  rw [actual_finite_wp_standard_klein_frontier]
  exact subset_iUnion Side j

private theorem boundary_subset_disk : Boundary ⊆ Disk := by
  rw [actual_finite_wp_standard_klein_frontier]
  exact iUnion_subset actual_finite_wp_standard_klein_side_disk

private theorem boundary_side_exists (q : Boundary) : ∃ j, q.val ∈ Side j := by
  exact mem_iUnion.mp (actual_finite_wp_standard_klein_frontier ▸ q.property)

private def boundaryShift (d : Fin 3 → ℝ) (t : ℝ) (q : Boundary) : Boundary := by
  let j := Classical.choose (boundary_side_exists q)
  have hJ : q.val ∈ Side j := Classical.choose_spec (boundary_side_exists q)
  refine ⟨Shift j (t * d j) q.val,side_subset_boundary j ?_⟩
  rw [←actual_finite_wp_klein_side_translation_image j (t * d j)]
  exact mem_image_of_mem _ hJ

private theorem boundaryShift_eq (d : Fin 3 → ℝ) (t : ℝ) (q : Boundary) (j : Fin 3)
    (hq : q.val ∈ Side j) : (boundaryShift d t q).val = Shift j (t * d j) q.val := by
  let k := Classical.choose (boundary_side_exists q)
  have hk : q.val ∈ Side k := Classical.choose_spec (boundary_side_exists q)
  change Shift k (t * d k) q.val = _
  by_cases he : k = j
  · rw [he]
  · have hn := actual_finite_wp_standard_klein_sides_meet_at_ideal he hk hq
    rw [actual_finite_wp_klein_side_translation_fix_ideal k _ hk hn,
      actual_finite_wp_klein_side_translation_fix_ideal j _ hq hn]

private theorem boundaryShift_inverse (d : Fin 3 → ℝ) (t : ℝ) (q : Boundary) :
    boundaryShift d (-t) (boundaryShift d t q) = q := by
  obtain ⟨j,hj⟩ := boundary_side_exists q
  have hMove : (boundaryShift d t q).val ∈ Side j := by
    rw [boundaryShift_eq d t q j hj,←actual_finite_wp_klein_side_translation_image j (t * d j)]
    exact mem_image_of_mem _ hj
  apply Subtype.ext
  rw [boundaryShift_eq d (-t) _ j hMove,boundaryShift_eq d t q j hj,neg_mul]
  exact actual_finite_wp_klein_side_translation_inv j _
    (actual_finite_wp_standard_klein_side_disk j hj)

private theorem boundaryShift_continuous (d : Fin 3 → ℝ) :
    Continuous fun z : Boundary × ℝ => boundaryShift d z.2 z.1 := by
  let A (j : Fin 3) : Set (Boundary × ℝ) := {z | z.1.val ∈ Side j}
  have hCover : (⋃ j, A j) = univ := by
    apply eq_univ_iff_forall.mpr
    intro z
    exact mem_iUnion.mpr (boundary_side_exists z.1)
  have hClosed (j : Fin 3) : IsClosed (A j) := by
    apply IsClosed.preimage (continuous_subtype_val.comp continuous_fst)
    have hEq : Side j = Hull ∩ {q : ℂ | if j = 0 then q.re - q.im = 1
        else if j = 1 then q.re + q.im = 1 else q.re = 0} := by
      ext q
      exact actual_finite_wp_standard_klein_side_iff j q
    rw [hEq]
    apply actual_finite_wp_standard_klein_hull_closed.inter
    fin_cases j
    · change IsClosed {q : ℂ | q.re - q.im = 1}
      exact isClosed_eq (Complex.continuous_re.sub Complex.continuous_im) continuous_const
    · change IsClosed {q : ℂ | q.re + q.im = 1}
      exact isClosed_eq (Complex.continuous_re.add Complex.continuous_im) continuous_const
    · change IsClosed {q : ℂ | q.re = 0}
      exact isClosed_eq Complex.continuous_re continuous_const
  have hOn (j : Fin 3) :
      ContinuousOn (fun z : Boundary × ℝ => (boundaryShift d z.2 z.1).val) (A j) := by
    let B (z : Boundary × ℝ) : Disk × ℝ := (⟨z.1.val,boundary_subset_disk z.1.property⟩,z.2 * d j)
    have hB : Continuous B :=
      ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk
        (continuous_snd.mul_const _)
    exact ((continuous_actual_finite_wp_klein_side_translation j).comp hB).continuousOn.congr
      (fun z hz => boundaryShift_eq d z.2 z.1 j hz)
  exact ((locallyFinite_of_finite A).continuous hCover hClosed hOn).subtype_mk _

private theorem boundaryShift_continuous_parameter (d : Fin 3 → ℝ) (t : ℝ) :
    Continuous (boundaryShift d t) := by
  have h : Continuous fun q : Boundary => (q,t) := continuous_id.prodMk continuous_const
  have hc := (boundaryShift_continuous d).comp h
  change Continuous (boundaryShift d t) at hc
  exact hc

/-- The simultaneous side translation family, on the actual compact triangle boundary. -/
def actualFiniteWPTriangleBoundaryFamily (d : Fin 3 → ℝ) (t : ℝ) : Boundary ≃ₜ Boundary where
  toFun := boundaryShift d t
  invFun := boundaryShift d (-t)
  left_inv := boundaryShift_inverse d t
  right_inv q := by simpa only [neg_neg] using boundaryShift_inverse d (-t) q
  continuous_toFun := boundaryShift_continuous_parameter d t
  continuous_invFun := boundaryShift_continuous_parameter d (-t)

theorem continuous_actual_finite_wp_triangle_boundary_family (d : Fin 3 → ℝ) :
    Continuous fun z : Boundary × ℝ => actualFiniteWPTriangleBoundaryFamily d z.2 z.1 :=
  boundaryShift_continuous d

theorem continuous_actual_finite_wp_triangle_boundary_family_inv (d : Fin 3 → ℝ) :
    Continuous fun z : Boundary × ℝ => (actualFiniteWPTriangleBoundaryFamily d z.2).symm z.1 := by
  change Continuous fun z : Boundary × ℝ => boundaryShift d (-z.2) z.1
  have h : Continuous fun z : Boundary × ℝ => (z.1,-z.2) :=
    continuous_fst.prodMk continuous_snd.neg
  have hc := (boundaryShift_continuous d).comp h
  change Continuous (fun z : Boundary × ℝ => boundaryShift d (-z.2) z.1) at hc
  exact hc

theorem actual_finite_wp_triangle_boundary_family_zero (d : Fin 3 → ℝ) :
    actualFiniteWPTriangleBoundaryFamily d 0 = Homeomorph.refl Boundary := by
  apply Homeomorph.ext
  intro q
  obtain ⟨j,hj⟩ := boundary_side_exists q
  apply Subtype.ext
  change (boundaryShift d 0 q).val = q.val
  rw [boundaryShift_eq d 0 q j hj,zero_mul]
  exact actual_finite_wp_klein_side_translation_zero j (boundary_subset_disk q.property)

theorem actual_finite_wp_triangle_boundary_family_on_side (d : Fin 3 → ℝ) (t : ℝ)
    (q : Boundary) (j : Fin 3) (hq : q.val ∈ Side j) :
    (actualFiniteWPTriangleBoundaryFamily d t q).val = Shift j (t * d j) q.val :=
  boundaryShift_eq d t q j hq

theorem actual_finite_wp_triangle_boundary_family_fixes_ideal (d : Fin 3 → ℝ) (t : ℝ)
    (q : Boundary) (h : ‖q.val‖ = 1) :
    (actualFiniteWPTriangleBoundaryFamily d t q).val = q.val := by
  obtain ⟨j,hj⟩ := boundary_side_exists q
  rw [actual_finite_wp_triangle_boundary_family_on_side d t q j hj]
  exact actual_finite_wp_klein_side_translation_fix_ideal j _ hj h

end WP.V5.Brownian.BC
