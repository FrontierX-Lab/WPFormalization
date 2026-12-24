import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.KleinEdgeCoordinates
import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.KleinRibbonRailTransport

/-! The common affine edge frame retains both the actual right-hand side
and the clockwise radial differential under changes of deck lift. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.GeodesicNeighborhood

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.HyperbolicDirichlet WP.Geometry.EuclideanConvexFan

/-- Linear part of the original clockwise affine Klein frame. -/
def kleinOrientedEdgeLinear (A B : ℂ) : ℂ →L[ℝ] (ℝ × ℝ) :=
  let u := B - A
  let v := -(u * Complex.I)
  let d := (cross u v)⁻¹
  (d • (-crossCLM v)).prod (d • crossCLM u)

theorem kleinOrientedEdgeFrame_eq_linear (A B : ℂ) (hAB : A ≠ B) (z : ℂ) :
    kleinOrientedEdgeFrame A B hAB z = kleinOrientedEdgeLinear A B (z-A) := by
  let u := B-A
  let v := -(u * Complex.I)
  change (cross (z-A) v / cross u v,cross u (z-A) / cross u v) =
    (((cross u v)⁻¹ • (-crossCLM v)) (z-A),((cross u v)⁻¹ • crossCLM u) (z-A))
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.neg_apply,
    smul_eq_mul,crossCLM_apply]
  rw [cross_swap (z-A) v]
  apply Prod.ext <;> exact (div_eq_inv_mul _ _)

theorem kleinOrientedEdgeFrame_hasStrictFDerivAt
    (A B : ℂ) (hAB : A ≠ B) (z : ℂ) :
    HasStrictFDerivAt (kleinOrientedEdgeFrame A B hAB) (kleinOrientedEdgeLinear A B) z := by
  have he : (kleinOrientedEdgeFrame A B hAB : ℂ → ℝ × ℝ) =
      fun x => kleinOrientedEdgeLinear A B x - kleinOrientedEdgeLinear A B A := by
    funext x
    rw [kleinOrientedEdgeFrame_eq_linear,map_sub]
  rw [he]
  exact (kleinOrientedEdgeLinear A B).hasStrictFDerivAt.sub_const _

theorem kleinOrientedEdgeLinear_snd_pos_iff
    (A B : ℂ) (hAB : A ≠ B) (z : ℂ) :
    0 < (kleinOrientedEdgeLinear A B z).2 ↔ cross (B-A) z < 0 := by
  have h := kleinOrientedEdgeFrame_snd_pos_iff A B hAB (A+z)
  rw [kleinOrientedEdgeFrame_eq_linear] at h
  have hZ : A + z - A = z := by abel
  simpa only [hZ] using h

/-- The actual deck change preserves the strictly clockwise side in
either frame defined by the original lifted edge. -/
theorem actual_deck_klein_clockwise_side_iff (Γ : Subgroup SL(2, ℝ)) (γ : Γ)
    (z x y : ℍ) (h : z ≠ x) :
    0 < (kleinOrientedEdgeFrame (klein (γ • z)) (klein (γ • x))
      (fun he => h (smul_left_cancel γ (klein_injective he))) (klein (γ • y))).2 ↔
      0 < (kleinOrientedEdgeFrame (klein z) (klein x)
        (fun he => h (klein_injective he)) (klein y)).2 := by
  rw [kleinOrientedEdgeFrame_snd_pos_iff,kleinOrientedEdgeFrame_snd_pos_iff]
  rw [cross_swap (klein (γ • x)-klein (γ • z)),
    cross_swap (klein x-klein z),neg_lt_zero,neg_lt_zero]
  exact ConvexDomain.actual_deck_klein_orient_pos_iff Γ γ z y x

/-- The transported radial differential is strictly clockwise in the
actual common edge frame exactly when it is strictly clockwise in the
original vertex sheet. -/
theorem actual_deck_klein_clockwise_differential_iff
    (Γ : Subgroup SL(2, ℝ)) (γ : Γ) (z x : ℍ) (h : z ≠ x) (u : ℂ) :
    let g := Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℝ))
    0 < (kleinOrientedEdgeLinear (klein (γ • z)) (klein (γ • x))
      (kleinChartDerivative g (klein z) u)).2 ↔
      cross (klein x - klein z) u < 0 := by
  dsimp only
  let g := Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℝ))
  let D := kleinChartDerivative g (klein z)
  let scale := kleinActionDenom g (klein x) / kleinActionDenom g (klein z)
  have hScale : 0 < scale := div_pos (kleinActionDenom_pos g _ (klein_norm_lt_one x))
    (kleinActionDenom_pos g _ (klein_norm_lt_one z))
  have hD : D (klein x - klein z) = scale • (klein (γ • x) - klein (γ • z)) := by
    have ht := kleinChartDerivative_chord g (klein z) (klein x)
      (klein_norm_lt_one z).le (klein_norm_lt_one x).le
    rwa [kleinAction_klein,kleinAction_klein] at ht
  have h' : klein (γ • z) ≠ klein (γ • x) :=
    fun he => h (smul_left_cancel γ (klein_injective he))
  rw [kleinOrientedEdgeLinear_snd_pos_iff _ _ h']
  rw [cross_swap (klein (γ • x)-klein (γ • z)),
    cross_swap (klein x-klein z),neg_lt_zero,neg_lt_zero]
  have hg := actual_deck_klein_derivative_cross_pos_iff Γ γ z u (klein x-klein z)
  change (0 < cross (D u) (D (klein x-klein z)) ↔ _) at hg
  rw [hD,cross_smul_right,mul_pos_iff_of_pos_left hScale] at hg
  exact hg

end WP.V5.Stage1.GeodesicNeighborhood
