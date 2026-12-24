import Papers.WP.Proof.AlgebraicGeometry.ActualPencilNodeEvaluation

/-! Raising the degree while preserving the prescribed jets and avoiding the pole divisor. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory IsLocalRing TopologicalSpace
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

theorem unit_sub_of_nonunit {A : Type} [CommRing A] [IsLocalRing A] {x y : A}
    (hx : IsUnit x) (hy : y ∈ maximalIdeal A) : IsUnit (x-y) := by
  apply (isUnit_or_isUnit_of_isUnit_add (a := x-y) (b := y) ?_).resolve_right hy
  rwa [sub_add_cancel]

theorem graded_power {K A : Type} [Field K] [CommRing A] [Algebra K A]
    (G : ℕ → Submodule K A) [GradedAlgebra G] {s : A} (hs : s ∈ G 1) (n : ℕ) : s ^ n ∈ G n := by
  simpa using SetLike.pow_mem_graded n hs

theorem raised_degree {K A I : Type} [Field K] [CommRing A] [Algebra K A]
    (G : ℕ → Submodule K A) [GradedAlgebra G] [Finite I]
    {s t : A} (hs : s ∈ G 1) (ht : t ∈ G 1) (c : I → K) {m : ℕ} (b : G m) :
    ∃ (k : ℕ) (_ : 0 < k) (a : G (m+k)),
      (∀ {T : Type} [CommRing T] [IsLocalRing T] (φ : A →+* T),
        IsUnit (φ s) → φ t ∈ maximalIdeal T → IsUnit (φ a.val)) ∧
      ∀ {T : Type} [CommRing T] [IsLocalRing T] (φ : A →+* T) (j : I),
        φ (s - algebraMap K A (c j) * t) ∈ maximalIdeal T →
        φ a.val - φ b.val * φ t ^ k ∈ maximalIdeal T ^ 2 := by
  classical
  let _ := Fintype.ofFinite I
  let z (j : I) := s - algebraMap K A (c j) * t
  let k := 1 + ∑ _ : I, 2
  let r := s ^ (m + 1) * ∏ j : I, z j ^ 2
  have hz (j) : z j ∈ G 1 := by
    unfold z
    rw [← Algebra.smul_def]
    exact (G 1).sub_mem hs ((G 1).smul_mem _ ht)
  have hr : r ∈ G (m+k) := by
    unfold k
    rw [← add_assoc]
    exact SetLike.mul_mem_graded (graded_power G hs (m+1))
      (SetLike.prod_mem_graded G (fun _ : I => 2) (fun j => z j ^ 2)
        (fun j _ => graded_power G (hz j) 2))
  have hk : 0 < k := Nat.add_pos_left one_pos _
  refine ⟨k,hk,⟨r + b.val * t ^ k,(G _).add_mem hr <|
    SetLike.mul_mem_graded b.property (graded_power G ht k)⟩, ?_, ?_⟩
  · intro T _ _ φ hs' ht'
    have hy : φ b.val * φ t ^ k ∈ maximalIdeal T := Ideal.mul_mem_left _ _
      (Ideal.pow_le_self hk.ne' (Ideal.pow_mem_pow ht' k))
    have hr' : IsUnit (φ r) := by
      unfold r
      rw [map_mul, map_pow, map_prod]
      apply (hs'.pow _).mul
      apply IsUnit.prod_iff.mpr
      intro i _
      unfold z
      rw [map_pow, map_sub, map_mul]
      exact (unit_sub_of_nonunit hs' (Ideal.mul_mem_left _ _ ht')).pow _
    change IsUnit (φ (r + b.val * t ^ k))
    rw [map_add, map_mul φ b.val, map_pow φ t, ← sub_neg_eq_add]
    exact unit_sub_of_nonunit hr' ((maximalIdeal T).neg_mem hy)
  · intro T _ _ φ j hj
    change φ (r + b.val * t ^ k) - _ ∈ _
    rw [map_add, map_mul φ b.val, map_pow φ t, add_sub_cancel_right]
    obtain ⟨w, hw⟩ := Finset.dvd_prod_of_mem (fun i : I => z i ^ 2) (Finset.mem_univ j)
    unfold r
    rw [hw, map_mul, map_mul φ (z j ^ 2), map_pow φ (z j)]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hj 2))

end WP.AlgebraicGeometry.MarkedCurves.PencilGrad
