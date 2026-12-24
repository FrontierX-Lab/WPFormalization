import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.Chain

/-! Taking the infimum over the representatives of each lifetime-tree point
and then over chains has exactly the same cost as using the original
coding times with free moves inside each lifetime-tree fiber. This is the
order of infima in the two Curien–Le Gall quotient definitions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ENNReal

namespace WP.V5.Brownian.TangentCoding

variable {A B : Type*} (R : A → A → Prop) (cost : A → A → ℝ≥0∞)

private theorem chainEDistance_representatives {x x' y y' : A}
    (hx : R x x') (hy : R y y') :
    chainEDistance R cost x y = chainEDistance R cost x' y' := by
  let _ : PseudoEMetricSpace A := codePremetric R cost
  have hx' : edist x x' = 0 := chainEDistance_zero_of_tree_same R cost hx
  have hy' : edist y y' = 0 := chainEDistance_zero_of_tree_same R cost hy
  change edist x y = edist x' y'
  have h (u u' w w' : A) (hu : edist u u' = 0) (hw : edist w w' = 0) :
      edist u w ≤ edist u' w' := by
    calc
      _ ≤ edist u u' + edist u' w := edist_triangle _ _ _
      _ = edist u' w := by rw [hu,zero_add]
      _ ≤ edist u' w' + edist w' w := edist_triangle _ _ _
      _ = edist u' w' := by rw [edist_comm w' w,hw,add_zero]
  exact le_antisymm (h _ _ _ _ hx' hy')
    (h _ _ _ _ ((edist_comm x' x).trans hx') ((edist_comm y' y).trans hy'))

/-- The exact lower envelope over both original coding representatives. -/
def treeRepresentativeLabelCost (p : A → B) (u v : B) : ℝ≥0∞ :=
  ⨅ x : A, ⨅ y : A, ⨅ (_ : p x = u), ⨅ (_ : p y = v), cost x y

theorem treeRepresentativeLabelCost_le (p : A → B) (x y : A) :
    treeRepresentativeLabelCost cost p (p x) (p y) ≤ cost x y :=
  iInf_le_of_le x (iInf_le_of_le y (iInf_le_of_le rfl (iInf_le_of_le rfl le_rfl)))

/-- The raw time-chain distance is exactly the successive infimum over
original representatives and finite label chains in the lifetime tree. -/
theorem chainEDistance_eq_tree_representative_infimum
    (p : A → B) (hp : Function.Surjective p) (hR : ∀ x y, p x = p y ↔ R x y)
    (x y : A) :
    chainEDistance R cost x y =
      chainEDistance Eq (treeRepresentativeLabelCost cost p) (p x) (p y) := by
  let s : B → A := fun b => Classical.choose (hp b)
  have hs (b : B) : p (s b) = b := Classical.choose_spec (hp b)
  apply le_antisymm
  · rw [chainEDistance_representatives R cost
      ((hR x (s (p x))).mp (hs (p x)).symm) ((hR y (s (p y))).mp (hs (p y)).symm)]
    apply le_chainEDistance Eq (treeRepresentativeLabelCost cost p)
      (PseudoEMetricSpace.induced s (codePremetric R cost))
    · rintro a _ rfl
      exact (codePremetric R cost).edist_self _
    · intro a b
      change chainEDistance R cost (s a) (s b) ≤ treeRepresentativeLabelCost cost p a b
      refine le_iInf fun u => le_iInf fun v => le_iInf fun hu => le_iInf fun hv => ?_
      rw [chainEDistance_representatives R cost
        ((hR (s a) u).mp ((hs a).trans hu.symm)) ((hR (s b) v).mp ((hs b).trans hv.symm))]
      exact chainEDistance_le_labelCost R cost u v
  · apply le_chainEDistance R cost
      (PseudoEMetricSpace.induced p (codePremetric Eq (treeRepresentativeLabelCost cost p)))
    · intro u v huv
      change chainEDistance Eq (treeRepresentativeLabelCost cost p) (p u) (p v) = 0
      rw [(hR u v).mpr huv]
      exact (codePremetric Eq (treeRepresentativeLabelCost cost p)).edist_self _
    · intro u v
      exact (chainEDistance_le_labelCost Eq (treeRepresentativeLabelCost cost p) (p u) (p v)).trans
        (treeRepresentativeLabelCost_le cost p u v)

end WP.V5.Brownian.TangentCoding
