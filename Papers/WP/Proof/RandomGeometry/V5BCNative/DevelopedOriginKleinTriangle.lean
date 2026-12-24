import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinFoldedSites
import Papers.WP.Proof.Geometry.ClosedDiskKleinOrientation
import Papers.WP.Proof.Geometry.SLTwoIdealKleinTransport

/-! The original atlas triangle is the convex hull of its three genuine Klein ideal points. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

open Set Metric
open scoped UpperHalfPlane MatrixGroups Pointwise
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.EuclideanConvexFan

namespace WP.V5.Brownian.BC

open WP.V5.Brownian.BC.Geometry CyclicReroot
open WP.V5.Local WP.V5.Local.Representation

/-- The original ordered corners 0, 1, infinity, in the fixed Klein disk. -/
def triangleKleinCorner : Fin 3 → ℂ := ![-Complex.I,1,Complex.I]

theorem triangleKleinCorner_norm (j : Fin 3) : ‖triangleKleinCorner j‖ = 1 := by
  fin_cases j <;> simp [triangleKleinCorner]

/-- An SL representative of the original corner frame. -/
def triangleCornerSL (j : Fin 3) : SL(2,ℝ) := triangleCycleMatrix^(2-j.val)

theorem triangleCornerSL_mk (j : Fin 3) : (QuotientGroup.mk (triangleCornerSL j):PSL2) =
    cubicOriginFrame j := by
  exact (QuotientGroup.mk' _).map_pow _ _

theorem triangleCornerSL_klein_I (j : Fin 3) :
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (triangleCornerSL j)) Complex.I =
      triangleKleinCorner j := by
  have hg (S : SL(2,ℝ)) (i k : Fin 2) :
      Matrix.SpecialLinearGroup.mapGL ℝ S i k = S i k := rfl
  apply Complex.ext <;>
    fin_cases j <;>
    norm_num [triangleCornerSL,triangleKleinCorner,triangleCycleMatrix,kleinAction,
      fractionalAffine,kleinActionNumer,kleinActionDenom,hg,pow_two,Matrix.mul_apply,
      Fin.sum_univ_two]

private theorem triangleRegion_klein_inequalities (z : ℍ) :
    z ∈ triangleRegion ↔ 0 ≤ (klein z).re ∧ (klein z).re+(klein z).im ≤ 1 ∧
      (klein z).re-(klein z).im ≤ 1 := by
  rw [triangleRegion_iff]
  have hD := kleinDenom_pos z
  have h0 : 0 ≤ (klein z).re ↔ 0 ≤ z.re := by
    change 0 ≤ 2*z.re/kleinDenom z ↔ _
    rw [←mul_nonneg_iff_of_pos_right hD,div_mul_cancel₀ _ hD.ne',
      mul_nonneg_iff_of_pos_left (by norm_num : (0:ℝ)<2)]
  have h1 : (klein z).re+(klein z).im ≤ 1 ↔ z.re ≤ 1 := by
    change 2*z.re/kleinDenom z+(z.re^2+z.im^2-1)/kleinDenom z ≤ 1 ↔ _
    rw [←add_div,div_le_iff₀ hD]
    dsimp only [kleinDenom]
    constructor <;> intro h <;> linarith only [h]
  have h2 : (klein z).re-(klein z).im ≤ 1 ↔ z.re ≤ Complex.normSq (z:ℂ) := by
    change 2*z.re/kleinDenom z-(z.re^2+z.im^2-1)/kleinDenom z ≤ 1 ↔ _
    rw [←sub_div,div_le_iff₀ hD,Complex.normSq_apply]
    simp only [kleinDenom,UpperHalfPlane.coe_re,UpperHalfPlane.coe_im]
    constructor <;> intro h <;> nlinarith only [h]
  rw [h0,h1,h2]

/-- The closed original triangle consists of exactly the interior-disk points
of the three-corner hull, including all physical side points. -/
theorem triangleRegion_eq_klein_preimage_hull :
    triangleRegion = klein ⁻¹' convexHull ℝ ({-Complex.I,1,Complex.I}:Set ℂ) := by
  let s : Set ℂ := {-Complex.I,1,Complex.I}
  ext z
  rw [triangleRegion_klein_inequalities]
  change (0 ≤ (klein z).re ∧ (klein z).re+(klein z).im ≤ 1 ∧
    (klein z).re-(klein z).im ≤ 1) ↔ klein z ∈ convexHull ℝ s
  let q := klein z
  have h0 (q : ℂ) : orient Complex.I (-Complex.I) q = 2*q.re := by
    simp [orient,cross]
    ring
  have h1 (q : ℂ) : orient (1:ℂ) Complex.I q = 1-q.re-q.im := by
    simp [orient,cross]
    ring
  have h2 (q : ℂ) : orient (-Complex.I) (1:ℂ) q = 1-q.re+q.im := by
    simp [orient,cross]
    ring
  constructor
  · rintro ⟨hR,hU,hL⟩
    apply triangle_of_orient (-Complex.I) 1 Complex.I q
    · rw [h2]
      norm_num
    · rw [h2]
      linarith
    · rw [h1]
      linarith
    · rw [h0]
      linarith
  · intro h
    have hR : 0 ≤ orient Complex.I (-Complex.I) q := convexHull_orient_nonneg _ _ s
      (by intro u hu; rcases hu with rfl | rfl | rfl <;> norm_num [h0]) q h
    have hU : 0 ≤ orient (1:ℂ) Complex.I q := convexHull_orient_nonneg _ _ s
      (by intro u hu; rcases hu with rfl | rfl | rfl <;> norm_num [h1]) q h
    have hL : 0 ≤ orient (-Complex.I) (1:ℂ) q := convexHull_orient_nonneg _ _ s
      (by intro u hu; rcases hu with rfl | rfl | rfl <;> norm_num [h2]) q h
    rw [h0] at hR
    rw [h1] at hU
    rw [h2] at hL
    exact ⟨by linarith,by linarith,by linarith⟩

/-- Every lift of the actual model triangle has the true transformed
closed-disk convex hull, with exactly the three transformed ideal points. -/
theorem sl_image_triangleRegion_eq_klein_preimage_hull (S : SL(2,ℝ)) :
    (fun z : ℍ => S • z) '' triangleRegion =
      klein ⁻¹' convexHull ℝ (Set.range (fun j =>
        kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) (triangleKleinCorner j))) := by
  let s : Set ℂ := {-Complex.I,1,Complex.I}
  let g := Matrix.SpecialLinearGroup.mapGL ℝ S
  have hs : s ⊆ closedBall (0:ℂ) 1 := by
    intro q hq
    rcases hq with rfl | rfl | rfl <;> simp
  have hB : ∀ w ∈ convexHull ℝ s, ‖w‖ ≤ 1 := by
    intro w hw
    simpa using convexHull_min hs (convex_closedBall (0:ℂ) 1) hw
  rw [triangleRegion_eq_klein_preimage_hull,sl_image_klein_preimage_closedDisk S _ hB]
  have hh := fractionalAffine_image_convexHull_eq (kleinActionNumer g) (kleinActionDenom g)
    (kleinActionNumer_combo g) (kleinActionDenom_combo g) s
    (fun q hq => kleinActionDenom_pos_closed g q (hB q hq))
  change kleinAction g '' convexHull ℝ s = convexHull ℝ (kleinAction g '' s) at hh
  rw [hh]
  congr 2
  ext q
  constructor
  · rintro ⟨u,hu,rfl⟩
    rcases hu with rfl | rfl | rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  · rintro ⟨j,rfl⟩
    exact ⟨triangleKleinCorner j,by fin_cases j <;> simp [s,triangleKleinCorner],rfl⟩

end WP.V5.Brownian.BC
