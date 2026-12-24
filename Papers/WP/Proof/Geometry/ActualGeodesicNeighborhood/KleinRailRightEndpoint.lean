import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.KleinRailAffineTransport

/-! A terminal vertex chart is oriented out of the endpoint. In the
common edge chart its incoming line has the reversed orientation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.GeodesicNeighborhood

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.HyperbolicDirichlet WP.Geometry.EuclideanConvexFan

private theorem cross_sub_right_local (u v w : ℂ) :
    cross u (v-w) = cross u v - cross u w := by
  simp only [cross,Complex.sub_re,Complex.sub_im]
  ring

/-- A point strictly left of the outgoing terminal ray is on the right
of the actual incoming edge in its common oriented affine frame. -/
theorem actual_deck_terminal_rail_clockwise_iff
    (Γ : Subgroup SL(2, ℝ)) (γ : Γ) (A B : ℂ) (hAB : A ≠ B)
    (z x y : ℍ) (s : ℝ) (hs : s < 1)
    (hz : klein (γ • z) = A + s • (B-A)) (hx : klein (γ • x) = B) :
    0 < (kleinOrientedEdgeFrame A B hAB (klein (γ • y))).2 ↔
      0 < cross (klein z - klein x) (klein y - klein x) := by
  rw [kleinOrientedEdgeFrame_snd_pos_iff]
  have hDir : klein (γ • z) - klein (γ • x) = (s-1) • (B-A) := by
    rw [hz,hx,sub_smul,one_smul]
    abel
  have he : klein (γ • y) - klein (γ • x) = (klein (γ • y) - A) - (B-A) := by
    rw [hx]
    abel
  have hSign :
      0 < cross (klein (γ • z) - klein (γ • x)) (klein (γ • y) - klein (γ • x)) ↔
      cross (B-A) (klein (γ • y) - A) < 0 := by
    rw [hDir,he,cross_smul_left,cross_sub_right_local,
      WP.Geometry.EuclideanConvexFan.cross_self,sub_zero]
    have h : s-1 < 0 := sub_neg.mpr hs
    rw [mul_pos_iff]
    simp [not_lt.mpr h.le,h]
  exact hSign.symm.trans (ConvexDomain.actual_deck_klein_orient_pos_iff Γ γ x z y)

/-- At an interior point of an incoming edge the differential in its
common affine frame is clockwise precisely for a strictly leftward
vector in the outgoing terminal sheet. -/
theorem actual_deck_terminal_radial_clockwise_iff
    (Γ : Subgroup SL(2, ℝ)) (γ : Γ) (A B : ℂ) (hAB : A ≠ B)
    (z x : ℍ) (s : ℝ) (hs : s < 1)
    (hz : klein (γ • z) = A + s • (B-A)) (hx : klein (γ • x) = B) (v : ℂ) :
    let g := Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℝ))
    0 < (kleinOrientedEdgeLinear A B (kleinChartDerivative g (klein z) v)).2 ↔
      0 < cross (klein z - klein x) v := by
  dsimp only
  let g := Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℝ))
  let D := kleinChartDerivative g (klein z)
  let k := kleinActionDenom g (klein x) / kleinActionDenom g (klein z)
  have hk : 0 < k := div_pos (kleinActionDenom_pos g _ (klein_norm_lt_one x))
    (kleinActionDenom_pos g _ (klein_norm_lt_one z))
  have hD : D (klein x - klein z) = k • (klein (γ • x) - klein (γ • z)) := by
    have ht := kleinChartDerivative_chord g (klein z) (klein x)
      (klein_norm_lt_one z).le (klein_norm_lt_one x).le
    rwa [kleinAction_klein,kleinAction_klein] at ht
  have hDir : klein (γ • x) - klein (γ • z) = (1-s) • (B-A) := by
    rw [hz,hx,sub_smul,one_smul]
    abel
  have hDv : D (klein z - klein x) = (- (k * (1-s))) • (B-A) := by
    rw [show klein z - klein x = -(klein x-klein z) by abel,map_neg,hD,hDir,smul_smul,neg_smul]
  rw [kleinOrientedEdgeLinear_snd_pos_iff _ _ hAB]
  have h := actual_deck_klein_derivative_cross_pos_iff Γ γ z (klein z-klein x) v
  change (0 < cross (D (klein z-klein x)) (D v) ↔ _) at h
  rw [hDv,cross_smul_left,mul_pos_iff] at h
  have hNeg : -(k * (1-s)) < 0 := neg_lt_zero.mpr (mul_pos hk (sub_pos.mpr hs))
  simpa [not_lt.mpr hNeg.le,hNeg] using h

end WP.V5.Stage1.GeodesicNeighborhood
