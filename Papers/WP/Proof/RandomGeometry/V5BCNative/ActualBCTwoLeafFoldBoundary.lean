import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualBCTwoLeafChartWallReadout
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteBCChamberBoundary

/-! The original two-leaf chamber has exactly three folded leaves.
Each of the two axes avoids the two child walls crossed by the other. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open WP.V5.Brownian.BC.Geometry OpeningHead Common
open WP.V5.Local WP.V5.Local.FN
open WP.Geometry.HyperbolicModel.Axial.Classification

/-- The boundary leaves of the original two-leaf code are the root
and the two outgoing literal addresses. -/
theorem actual_bc_two_leaf_fold_index_cases (p : ℝ × ℝ)
    (a : OpeningFoldIndex (actualBCTwoLeafTree p)) :
    let t := actualBCTwoLeafTree p
    a.val = rootVertex (.inl t) ∨
      a.val = addressVertex (.inl t) [false] (by rfl) ∨
      a.val = addressVertex (.inl t) [true] (by rfl) := by
  intro t
  rcases a with ⟨⟨a,ha⟩,hLeaf⟩
  cases a with
  | none => exact Or.inl rfl
  | some a =>
    cases a with
    | nil =>
      change IsLeaf (.inl t) (addressVertex (.inl t) [] (by rfl)) at hLeaf
      contradiction
    | cons b tail =>
      cases tail with
      | nil => cases b
               · exact Or.inr (Or.inl rfl)
               · exact Or.inr (Or.inr rfl)
      | cons b' tail =>
        change ValidAddress (.inl t) ([b] ++ b' :: tail) at ha
        have hPre := validAddress_of_append [b] (b'::tail) ha
        have hTerminal : IsLeaf (.inl t) (addressVertex (.inl t) [b] hPre) := by
          cases b <;> rfl
        exact (no_extension_of_terminal hPre hTerminal (b'::tail) (by simp) ha).elim

/-- The real coordinate of a point on a finite Poincaré semicircle lies
strictly between its ideal endpoints. -/
theorem bc_semicircle_real_extent {a b : ℝ} (hab : a < b) {z : ℍ}
    (hz : z ∈ bcSemicircle a b) : a < z.re ∧ z.re < b := by
  change (z.re-a)*(z.re-b)+z.im^2 = 0 at hz
  have hp : 0 < (z.re-a)*(b-z.re) := by nlinarith only [hz,sq_pos_of_pos z.im_pos]
  rcases mul_pos_iff.mp hp with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
  · exact ⟨sub_pos.mp h₀,sub_pos.mp h₁⟩
  · exact ((not_lt_of_ge hab.le) ((sub_neg.mp h₁).trans (sub_neg.mp h₀))).elim

private theorem bc_disjoint_nested_wall {a b u v : ℝ} (hau : a < u)
    (huv : u < v) (hvb : v < b) :
    Disjoint (bcSemicircle a b) (bcSemicircle u v) := by
  apply disjoint_left.mpr
  intro z h₀ h₁
  have ⟨hl,hr⟩ := bc_semicircle_real_extent huv h₁
  have hG : (z.re-u)*(v-z.re) < (z.re-a)*(b-z.re) := by
    calc
      _ < (z.re-a)*(v-z.re) := mul_lt_mul_of_pos_right (by linarith) (sub_pos.mpr hr)
      _ < _ := mul_lt_mul_of_pos_left (by linarith) (by linarith)
  change (z.re-a)*(z.re-b)+z.im^2 = 0 at h₀
  change (z.re-u)*(z.re-v)+z.im^2 = 0 at h₁
  nlinarith only [h₀,h₁,hG]

/-- The inner axis misses the old vertical fold walls, and the outer
axis misses the old finite fold walls. -/
theorem bc_actual_two_leaf_unused_child_walls_disjoint (x y : ℝ)
    (hx : 0 < x) (hy : 0 < y) :
    let A := bcChildFoldSL 1 (Real.log y)
    let B := bcChildFoldSL 2 (-Real.log x)
    ∀ (hAB : 2 < |Matrix.trace (A*B : SL(2, ℝ)).val|)
      (hBA : 2 < |Matrix.trace (B*A : SL(2, ℝ)).val|),
    let I := range (hyperbolicAxis (A*B) hAB)
    let O := range (hyperbolicAxis (B*A) hBA)
    Disjoint I (bcVertical (-x) ∪ bcVertical (y+1)) ∧
      Disjoint O (bcSemicircle (-x) 0 ∪ bcSemicircle 1 (y+1)) := by
  intro A B hAB hBA I O
  obtain ⟨u,hu,v,hv,hU,hV⟩ := bc_child_fold_product_fixed_endpoints x y hx hy
  obtain ⟨a,ha,b,hb,hA,hB⟩ := bc_swapped_child_fold_product_fixed_endpoints x y hx hy
  have huv : u < v := by linarith [hu.2,hv.1]
  have hab : a < b := by linarith [ha,hb]
  have hI : I = bcSemicircle u v := bc_hyperbolic_axis_range_of_fixed_endpoints _ hAB u v huv hU hV
  have hO : O = bcSemicircle a b := bc_hyperbolic_axis_range_of_fixed_endpoints _ hBA a b hab hA hB
  rw [hI,hO]
  constructor
  · apply disjoint_left.mpr
    rintro z hz (h | h)
    · change z.re = -x at h
      exact (not_lt_of_ge (by rw [h]; exact hu.1.le)) (bc_semicircle_real_extent huv hz).1
    · change z.re = y+1 at h
      exact (not_lt_of_ge (by rw [h]; exact hv.2.le)) (bc_semicircle_real_extent huv hz).2
  · rw [disjoint_union_right]
    exact ⟨bc_disjoint_nested_wall ha (by linarith) (by linarith),
      bc_disjoint_nested_wall (by linarith) (by linarith) hb⟩

end WP.V5.Brownian.BC.FiniteForestGeometry
