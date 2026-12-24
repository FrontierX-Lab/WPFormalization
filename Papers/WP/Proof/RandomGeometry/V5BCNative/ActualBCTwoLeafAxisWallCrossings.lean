import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualBCTwoLeafAxisGeometry

/-! The nested child-product axes meet the four adjacent physical
semicircle and vertical wall lines in the required order. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open WP.Geometry.HyperbolicModel.Axial.Classification

def bcSemicircle (a b : ℝ) : Set ℍ :=
  {z | (z.re-a)*(z.re-b)+z.im^2 = 0}

def bcVertical (a : ℝ) : Set ℍ := {z | z.re = a}

private theorem bc_semicircle_pointOver {a b : ℝ} (z : ℍ) (hz : z ∈ bcSemicircle a b) :
    z.im^2 = (z.re-a)*(b-z.re) := by
  change (z.re-a)*(z.re-b)+z.im^2 = 0 at hz
  linear_combination hz

private theorem bc_semicircle_height_unique {a b : ℝ} (z w : ℍ)
    (hz : z ∈ bcSemicircle a b) (hw : w ∈ bcSemicircle a b) (h : z.re = w.re) :
    z = w := by
  apply UpperHalfPlane.ext_re_im h
  have hZ := bc_semicircle_pointOver z hz
  have hW := bc_semicircle_pointOver w hw
  rw [h] at hZ
  have hP : (z.im-w.im)*(z.im+w.im) = 0 := by linear_combination hZ - hW
  exact sub_eq_zero.mp ((mul_eq_zero.mp hP).resolve_right (add_pos z.im_pos w.im_pos).ne')

private theorem bc_semicircle_has_point {a b r : ℝ} (ha : a < r) (hb : r < b) :
    ∃ w : ℍ, w ∈ bcSemicircle a b ∧ w.re = r := by
  have h := mul_pos (sub_pos.mpr ha) (sub_pos.mpr hb)
  let w : ℍ := ⟨⟨r,Real.sqrt ((r-a)*(b-r))⟩,Real.sqrt_pos.2 h⟩
  refine ⟨w,?_,rfl⟩
  change (r-a)*(r-b)+(Real.sqrt ((r-a)*(b-r)))^2 = 0
  rw [Real.sq_sqrt h.le]
  ring

/-- Interlaced finite endpoints determine exactly one intersection for
the original two semicircle geodesics. -/
theorem bc_consecutive_semicircle_walls_cross_once {a b u v : ℝ}
    (hau : a < u) (hub : u < b) (hbv : b < v) :
    ∃! z : ℍ, z ∈ bcSemicircle a b ∩ bcSemicircle u v := by
  let G (r : ℝ) := (r-u)*(v-r) - (r-a)*(b-r)
  have hG : Continuous G := by unfold G; fun_prop
  have hU : G u < 0 := by
    have h := mul_pos (sub_pos.mpr hau) (sub_pos.mpr hub)
    unfold G
    rw [sub_self,zero_mul,zero_sub]
    exact neg_lt_zero.mpr h
  have hB : 0 < G b := by
    have h := mul_pos (sub_pos.mpr hub) (sub_pos.mpr hbv)
    unfold G
    rw [sub_self,mul_zero,sub_zero]
    exact h
  obtain ⟨r,hr,hZ⟩ := intermediate_value_Icc hub.le hG.continuousOn ⟨hU.le,hB.le⟩
  have hUr : u < r := by
    refine lt_of_le_of_ne hr.1 ?_
    intro he
    rw [he,hZ] at hU
    exact (lt_irrefl 0) hU
  have hrB : r < b := by
    refine lt_of_le_of_ne hr.2 ?_
    intro he
    rw [←he,hZ] at hB
    exact (lt_irrefl 0) hB
  obtain ⟨w,hw,hwR⟩ := bc_semicircle_has_point (hau.trans hUr) hrB
  have hSecond : w ∈ bcSemicircle u v := by
    have h := bc_semicircle_pointOver w hw
    rw [hwR] at h
    change (w.re-u)*(w.re-v)+w.im^2 = 0
    rw [hwR]
    unfold G at hZ
    linear_combination h - hZ
  refine ⟨w,⟨hw,hSecond⟩,?_⟩
  intro z hz
  have hz₀ := bc_semicircle_pointOver z hz.1
  have hz₁ := bc_semicircle_pointOver z hz.2
  have hDiff : (z.re-r) * (v+u-a-b) = 0 := by
    unfold G at hZ
    linear_combination hz₀ - hz₁ - hZ
  have hSlope : 0 < v+u-a-b := by linarith
  have hRe := sub_eq_zero.mp ((mul_eq_zero.mp hDiff).resolve_right hSlope.ne')
  exact bc_semicircle_height_unique z w hz.1 hw (hRe.trans hwR.symm)

theorem bc_nested_axis_intersects_vertical_once {a b r : ℝ} (ha : a < r) (hb : r < b) :
    ∃! z : ℍ, z ∈ bcSemicircle a b ∩ bcVertical r := by
  obtain ⟨z,hz,hr⟩ := bc_semicircle_has_point ha hb
  refine ⟨z,⟨hz,hr⟩,?_⟩
  intro w hw
  exact bc_semicircle_height_unique w z hw.1 hz (hw.2.trans hr.symm)

/-- Both true axes avoid the root half-disk. The two finite child
walls intersect the inner axis once and the vertical walls intersect the
cyclically shifted axis once. -/
theorem bc_actual_two_leaf_axis_wall_intersections (x y : ℝ)
    (hx : 0 < x) (hy : 0 < y) :
    let A := bcChildFoldSL 1 (Real.log y)
    let B := bcChildFoldSL 2 (-Real.log x)
    ∀ (hAB : 2 < |Matrix.trace (A*B : SL(2, ℝ)).val|)
      (hBA : 2 < |Matrix.trace (B*A : SL(2, ℝ)).val|),
    let I := range (hyperbolicAxis (A*B) hAB)
    let O := range (hyperbolicAxis (B*A) hBA)
    (∃! z, z ∈ I ∩ bcSemicircle (-x) 0) ∧
      (∃! z, z ∈ I ∩ bcSemicircle 1 (y+1)) ∧
      (∃! z, z ∈ O ∩ bcVertical (-x)) ∧
      (∃! z, z ∈ O ∩ bcVertical (y+1)) ∧
      (∀ z ∈ I ∪ O, z.re < z.re^2 + z.im^2) := by
  intro A B hAB hBA I O
  obtain ⟨u,hu,v,hv,hU,hV⟩ := bc_child_fold_product_fixed_endpoints x y hx hy
  obtain ⟨a,ha,b,hb,hA,hB⟩ := bc_swapped_child_fold_product_fixed_endpoints x y hx hy
  have huv : u < v := by linarith [hu.2,hv.1]
  have hab : a < b := by linarith [ha,hb]
  have hI : I = bcSemicircle u v := bc_hyperbolic_axis_range_of_fixed_endpoints _ hAB u v huv hU hV
  have hO : O = bcSemicircle a b := bc_hyperbolic_axis_range_of_fixed_endpoints _ hBA a b hab hA hB
  rw [hI,hO]
  have h₀ : 0 < v := by linarith [hv.1]
  have h₁ : u < 1 := by linarith [hu.2]
  have h₂ : -x < b := by linarith
  have h₃ : a < y+1 := by linarith
  have hLeft := bc_consecutive_semicircle_walls_cross_once hu.1 hu.2 h₀
  rw [inter_comm] at hLeft
  refine ⟨hLeft,bc_consecutive_semicircle_walls_cross_once h₁ hv.1 hv.2,
    bc_nested_axis_intersects_vertical_once ha h₂,
    bc_nested_axis_intersects_vertical_once h₃ hb,?_⟩
  have hAvoid (l r : ℝ) (hl : l < 0) (hr : 1 < r) (z : ℍ) (hz : z ∈ bcSemicircle l r) :
      z.re < z.re^2 + z.im^2 := by
    by_cases h : z.re ∈ Ioo (0 : ℝ) 1
    · have hBigger : z.re*(1-z.re) < (z.re-l)*(r-z.re) := by
        calc
          _ < (z.re-l)*(1-z.re) := mul_lt_mul_of_pos_right (by linarith) (sub_pos.mpr h.2)
          _ < _ := mul_lt_mul_of_pos_left (by linarith) (by linarith [h.1])
      have := bc_semicircle_pointOver z hz
      nlinarith only [this,hBigger]
    · by_cases hX : z.re ≤ 0
      · nlinarith only [hX,sq_nonneg z.re,sq_pos_of_pos z.im_pos]
      · have hX' : 1 ≤ z.re := le_of_not_gt (fun hz => h ⟨lt_of_not_ge hX,hz⟩)
        nlinarith only [hX',mul_nonneg (by linarith : 0 ≤ z.re)
          (sub_nonneg.mpr hX'),sq_pos_of_pos z.im_pos]
  rintro z (hz | hz)
  · exact hAvoid _ _ hu.2 hv.1 z hz
  · exact hAvoid _ _ (ha.trans (by linarith)) (lt_trans (by linarith) hb) z hz

end WP.V5.Brownian.BC.FiniteForestGeometry
