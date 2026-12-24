import Papers.WP.Proof.Geometry.CuspClassDeformations
import Papers.WP.Proof.Geometry.FiniteDeepCuspBoundary
import Papers.WP.Proof.Topology.ClosedCylinderEnds

/-! The actual cusp closures are closed cylinders attached at the original
horocycles of the same deep truncation. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.Geometry.HyperbolicCusps

open WP.Geometry.HyperbolicModel WP.Topology

private def recenterHeightRay (a : ℝ) : Ici a ≃ₜ Ici (0 : ℝ) where
  toFun t := ⟨t.val-a,by
    change 0 ≤ t.val-a
    exact sub_nonneg.mpr t.property⟩
  invFun t := ⟨a+t.val,by
    change a ≤ a+t.val
    exact le_add_of_nonneg_right t.property⟩
  left_inv t := Subtype.ext (by change a+(t.val-a) = t.val; ring)
  right_inv t := Subtype.ext (by change a+t.val-a = t.val; ring)
  continuous_toFun := (continuous_subtype_val.sub continuous_const).subtype_mk _
  continuous_invFun := (continuous_const.add continuous_subtype_val).subtype_mk _

variable (G : Subgroup SL(2, ℝ)) [DiscreteTopology G] [IsCancelSMul G ℍ]
variable (e : ℝ) (he : 0 < e) (heq : e < 1 / 4)
variable (c : ParabolicCuspClass G)

local notation "q" => cuspClassShift G c
local notation "a" => cuspCutHeight q e
local notation "T" => actualClosedTailHomeomorph G (cuspClassPrimitive G c).val
  (cuspClassPrimitive G c).property (cuspClassFrame G c) q
  (cuspClassFrame_form G c) (cuspClassShift_ne_zero G c) e he heq
local notation "E" => Homeomorph.setCongr (congrArg closure (cuspClassRegionAt_representative G e c))

/-- The closed actual cusp has its original period circle and its full
signed height ray measured from the literal truncating horocycle. -/
def actualClosedCuspCylinder :
    closure (cuspClassRegionAt G e c) ≃ₜ Ici (0 : ℝ) × AddCircle q :=
  (E).trans ((T).symm.trans ((Homeomorph.prodComm _ _).trans
    ((recenterHeightRay a).prodCongr (Homeomorph.refl _))))

/-- The actual attaching horocycle is exactly radial zero. -/
theorem actualClosedCuspCylinder_zero_iff (x : closure (cuspClassRegionAt G e c)) :
    x.val ∉ cuspClassRegionAt G e c ↔ ((actualClosedCuspCylinder G e he heq c) x).1.val = 0 := by
  let r := (T).symm (E x)
  have hx : (T r).val = x.val := by
    change (T ((T).symm (E x))).val = x.val
    rw [(T).apply_symm_apply]
    rfl
  have h := actualClosedTailHomeomorph_mem G (cuspClassPrimitive G c).val
    (cuspClassPrimitive G c).property (cuspClassFrame G c) q
    (cuspClassFrame_form G c) (cuspClassShift_ne_zero G c) e he heq r
  rw [hx,← cuspClassRegionAt_representative G e c] at h
  change x.val ∉ cuspClassRegionAt G e c ↔ r.2.val - a = 0
  rw [h,not_lt,sub_eq_zero]
  exact ⟨fun h => le_antisymm h r.2.property,fun h => h.le⟩

/-- The actual deep parabolic truncation and its exact closed original cusp
tails form a cover, with distinct original centres carrying distinct ends. -/
def actualClosedCuspCylinders :
    ClosedCylinderEnds (deepParabolicTruncation G e) (fun c : ParabolicCuspClass G =>
      AddCircle (cuspClassShift G c)) where
  ends c := closure (cuspClassRegionAt G e c)
  closed _ := isClosed_closure
  disjoint := cuspClassClosedTails_pairwiseDisjoint G e he heq
  covers := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ deepParabolicTruncation G e
    · exact Or.inl hx
    · change ¬ x ∉ parabolicThinPart G e at hx
      have h := not_not.mp hx
      rw [parabolicThinPart_eq_cuspClassRegions] at h
      obtain ⟨c,hc⟩ := mem_iUnion.mp h
      exact Or.inr (mem_iUnion.mpr ⟨c,subset_closure hc⟩)
  chart c := actualClosedCuspCylinder G e he heq c
  zero_iff c x := by
    rw [← actualClosedCuspCylinder_zero_iff G e he heq c x]
    change x.val ∉ parabolicThinPart G e ↔ _
    rw [parabolicThinPart_eq_cuspClassRegions]
    constructor
    · exact fun hx hc => hx (mem_iUnion.mpr ⟨c,hc⟩)
    · intro hc hx
      obtain ⟨d,hd⟩ := mem_iUnion.mp hx
      by_cases he' : d = c
      · exact hc (he' ▸ hd)
      · exact Set.disjoint_left.mp (cuspClassClosedTails_pairwiseDisjoint G e he heq (Ne.symm he'))
          x.property (subset_closure hd)

end WP.Geometry.HyperbolicCusps
