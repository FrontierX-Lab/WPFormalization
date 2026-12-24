import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNAxialSideEndpoints
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginPhysicalTriangleArea
import Papers.WP.Proof.Geometry.ActualIncidentCyclicNeighbors

/-! The exact ordered contact sides remain the same after moving from the
cuff's axial coordinates to its original physical plane. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.EuclideanConvexFan

namespace WP.V5.Brownian.BC

/-- Positive determinant-one coordinate transport preserves the three
physical interior tests, including the original actual axis. -/
theorem actual_origin_fn_ideal_triangle_interior_frame_iff
    (B : SL(2, ℝ)) (a b c : ℂ) (hABC : 0 < orient a b c)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (z : ℍ) :
    let K := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ B)
    klein (B • z) ∈ interior (convexHull ℝ ({K a,K b,K c} : Set ℂ)) ↔
      klein z ∈ interior (convexHull ℝ ({a,b,c} : Set ℂ)) := by
  intro K
  let G := Matrix.SpecialLinearGroup.mapGL ℝ B
  have hSign (x y w : ℂ) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
      0 < orient (K x) (K y) (K w) ↔ 0 < orient x y w := by
    have he := (kleinAction_orient_sign_closed G x y w hx hy hw).1
    rwa [show G.val.det = 1 from B.det_coe,one_pow,one_mul] at he
  have hK : klein (B • z) = K (klein z) := (kleinAction_klein G _).symm
  have hO := (hSign a b c ha hb hc).mpr hABC
  rw [hK,ideal_triangle_interior_iff_chord_signs _ _ _ _ hO,
    ideal_triangle_interior_iff_chord_signs _ _ _ _ hABC]
  have hZ := (klein_norm_lt_one z).le
  rw [hSign a b _ ha hb hZ,hSign b c _ hb hc hZ,hSign c a _ hc ha hZ]

/-- The original physical contact occupies exactly the interval between
its computed incoming and outgoing sides in the moving frame. -/
theorem actual_origin_fn_tile_contact_landed_sides (B : SL(2, ℝ))
    {x b c : ℝ} (hxb : x < b) (hbc : b < c) (hx : x < 0) (hb : b ≠ 0) (hc : 0 < c) :
    let K := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ B)
    let a₀ := finiteKleinIdeal x
    let a₁ := finiteKleinIdeal b
    let a₂ := finiteKleinIdeal c
    let u := if 0 < b then x else b
    let v := if 0 < b then b else c
    let lo := actualOriginAxisCrossingParameter u v
    let hi := actualOriginAxisCrossingParameter x c
    let T := convexHull ℝ ({K a₀,K a₁,K a₂} : Set ℂ)
    lo < hi ∧
      klein (B • axis lo) ∈ openSegment ℝ (K (finiteKleinIdeal u)) (K (finiteKleinIdeal v)) ∧
      klein (B • axis hi) ∈ openSegment ℝ (K a₀) (K a₂) ∧
      (∀ r, klein (B • axis r) ∈ interior T ↔ r ∈ Ioo lo hi) := by
  intro K a₀ a₁ a₂ u v lo hi T
  obtain ⟨hOrder,hL,hR,hInside,_⟩ :=
    actual_origin_fn_axial_tile_contact_exact_intervals hxb hbc hx hb hc
  have hO := actual_origin_finite_axial_triangle_orientation hxb hbc
  have hDistinct (a b c : ℂ) (h : 0 < orient a b c) : a ≠ b := by
    intro he
    subst b
    simp [orient] at h
  have hUV : finiteKleinIdeal u ≠ finiteKleinIdeal v := by
    by_cases h : 0 < b
    · simpa only [u,v,ite_eq_left h] using hDistinct a₀ a₁ a₂ hO
    · have hO' : 0 < orient a₁ a₂ a₀ := by rwa [←orient_cyclic a₀ a₁ a₂]
      simpa only [u,v,ite_eq_right h] using hDistinct a₁ a₂ a₀ hO'
  have hXZ : a₀ ≠ a₂ := by
    have hO' : 0 < orient a₂ a₀ a₁ := by rwa [orient_cyclic a₂ a₀ a₁]
    exact (hDistinct a₂ a₀ a₁ hO').symm
  refine ⟨hOrder,?_,?_,fun r => ?_⟩
  · rw [←show K (klein (axis lo)) = klein (B • axis lo) from kleinAction_klein _ _]
    exact kleinAction_mem_openSegment _ _ _ _ (finiteKleinIdeal_norm _).le
      (finiteKleinIdeal_norm _).le hUV hL
  · rw [←show K (klein (axis hi)) = klein (B • axis hi) from kleinAction_klein _ _]
    exact kleinAction_mem_openSegment _ _ _ _ (finiteKleinIdeal_norm _).le
      (finiteKleinIdeal_norm _).le hXZ hR
  · apply (actual_origin_fn_ideal_triangle_interior_frame_iff B a₀ a₁ a₂ hO
      (finiteKleinIdeal_norm _).le (finiteKleinIdeal_norm _).le (finiteKleinIdeal_norm _).le
      (axis r)).trans
    exact hInside r

/-- Consecutive true boundary times determine the exact incoming and
outgoing parameters of a physical tile contact. -/
theorem actual_origin_fn_tile_contact_times_eq {g : ℝ → Prop} {a b lo hi : ℝ}
    (hab : a < b) (hIn : ∀ r ∈ Ioo a b, g r) (hA : ¬ g a) (hB : ¬ g b)
    (h : ∀ r, g r ↔ r ∈ Ioo lo hi) : a = lo ∧ b = hi := by
  have hSub : Ioo a b ⊆ Ioo lo hi := fun r hr => (h r).mp (hIn r hr)
  have hLE := (Ioo_subset_Ioo_iff hab).mp hSub
  refine ⟨le_antisymm ?_ hLE.1,le_antisymm hLE.2 ?_⟩
  · by_contra! he
    exact hA ((h a).mpr ⟨he,hab.trans_le hLE.2⟩)
  · by_contra! he
    exact hB ((h b).mpr ⟨hLE.1.trans_lt hab,he⟩)

end WP.V5.Brownian.BC
