import Papers.WP.Proof.Geometry.ActualGlobalConormalBaseChangeIso
import Papers.WP.Proof.Geometry.LocallyFreeModuleHomSheaf

/-! The genuine closed ideal is the unit module on an actual open
subscheme disjoint from the closed support. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.BaseChange
open WP.Geometry.SectionConormal.Comparison WP.Geometry.ModuleHomSheaf

namespace WP.AlgebraicGeometry.MarkedCurves

variable {D X : Scheme.{0}} (d : D ⟶ X)

private theorem evaluation_eq_zero_of_empty [IsEmpty D] : evaluation d = 0 := by
  ext U x
  change (evaluation d).app U x = (0 : unit X ⟶ (Scheme.Modules.pushforward d).obj (unit D)).app U x
  have h : d ⁻¹ᵁ U = ⊥ := by
    apply le_antisymm _ bot_le
    intro z _
    exact isEmptyElim z
  let _ : Subsingleton Γ(D, d ⁻¹ᵁ U) := h.symm ▸ inferInstanceAs (Subsingleton Γ(D, ⊥))
  exact @Subsingleton.elim Γ(D, d ⁻¹ᵁ U) _ _ _

/-- The inclusion of the actual ideal for an empty scheme is an isomorphism. -/
def actualClosedIdeal_unit_of_empty [IsEmpty D] : ideal d ≅ unit X where
  hom := inclusion d
  inv := kernel.lift (evaluation d) (𝟙 _) (by rw [evaluation_eq_zero_of_empty d, comp_zero])
  hom_inv_id := by
    apply (cancel_mono (inclusion d)).mp
    rw [Category.assoc, kernel.lift_ι, Category.comp_id, Category.id_comp]
  inv_hom_id := kernel.lift_ι _ _ _

variable {U : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j]

set_option maxHeartbeats 1050000 in
-- Use the actual closed pullback, which is the empty scheme on a disjoint open.
/-- On a genuine open disjoint from the actual closed support, the
original ideal pullback is the unit module. -/
def actualClosedIdeal_pullbackUnit_of_disjoint [IsClosedImmersion d]
    (h : Disjoint (Set.range j) (Set.range d)) :
    (Scheme.Modules.pullback j).obj (ideal d) ≅ unit U := by
  let D₀ := pullback j d
  let a := pullback.fst j d
  let b := pullback.snd j d
  have w : a ≫ j = b ≫ d := pullback.condition
  let _ : IsEmpty D₀ := ⟨fun x ↦ by
    have hx : j (a x) ∈ Set.range j := ⟨a x, rfl⟩
    have hy : j (a x) ∈ Set.range d :=
      ⟨b x, (congrArg (fun m : D₀ ⟶ X ↦ m x) w).symm⟩
    exact Set.disjoint_left.mp h hx hy⟩
  let H := IsPullback.of_hasPullback j d
  let _ : IsIso (beta d a j b w) := openBeta_isIso d a j b w H
  exact asIso (beta d a j b w) ≪≫ actualClosedIdeal_unit_of_empty a

end WP.AlgebraicGeometry.MarkedCurves
