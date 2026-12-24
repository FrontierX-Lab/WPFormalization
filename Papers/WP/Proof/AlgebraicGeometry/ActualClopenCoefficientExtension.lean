import Papers.WP.Proof.AlgebraicGeometry.ActualOpenModuleRestriction
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! Actual coefficients extend by zero from a true clopen scheme
component, on every original open and compatibly with restriction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X Y : Scheme.{0}} (f : Y ⟶ X) [IsOpenImmersion f]
  (hc : IsClosed (Set.range f))

/-- The original complement of the range of the actual clopen immersion. -/
def actualClopenComplement : X.Opens := ⟨(Set.range f)ᶜ, hc.isOpen_compl⟩

private abbrev C := actualClopenComplement f hc
private abbrev V (U : X.Opens) := f ''ᵁ (f ⁻¹ᵁ U)
private abbrev res {U V : X.Opens} (h : V ≤ U) := openCoefficientRestriction h

private theorem appIsoRestriction (U : X.Opens) :
    X.presheaf.map (homOfLE (f.image_preimage_le U)).op ≫
      (f.appIso (f ⁻¹ᵁ U)).hom = f.app U := by
  have h : f.app U ≫ (f.appIso (f ⁻¹ᵁ U)).inv =
      X.presheaf.map (homOfLE (f.image_preimage_le U)).op := f.app_appIso_inv U
  exact (congrArg (fun t => t ≫ (f.appIso (f ⁻¹ᵁ U)).hom) h.symm).trans (by
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id])

include hc
set_option maxHeartbeats 1100000 in
-- Glue original coefficients on the two disjoint parts of the same original open.
/-- The original section over a clopen part extends uniquely by zero
on the complementary part of every original open. -/
theorem actualClopenCoefficient_existsUnique (U : X.Opens) (b : Γ(Y, f ⁻¹ᵁ U)) :
    ∃! a : Γ(X, U), f.app U a = b ∧ res (inf_le_right : C f hc ⊓ U ≤ U) a = 0 := by
  let P : Bool → X.Opens
    | false => V f U
    | true => C f hc ⊓ U
  let h (j : Bool) : P j ≤ U := by
    cases j
    · exact f.image_preimage_le U
    · exact inf_le_right
  have hC : U ≤ iSup P := by
    intro x hx
    by_cases hp : x ∈ Set.range f
    · refine Opens.mem_iSup.mpr ⟨false, ?_⟩
      change x ∈ f ''ᵁ (f ⁻¹ᵁ U)
      rw [f.image_preimage_eq_opensRange_inf]
      exact ⟨hp, hx⟩
    · exact Opens.mem_iSup.mpr ⟨true, hp, hx⟩
  have hDis : P false ⊓ P true = ⊥ := by
    apply bot_unique
    intro x hx
    change x ∈ (f ''ᵁ (f ⁻¹ᵁ U)) ⊓ (C f hc ⊓ U) at hx
    rw [f.image_preimage_eq_opensRange_inf] at hx
    exact hx.2.1 hx.1.1
  let a : ∀ j, Γ(X, P j)
    | false => (f.appIso (f ⁻¹ᵁ U)).inv b
    | true => 0
  have hCompat : TopCat.Presheaf.IsCompatible X.presheaf P a := by
    intro i j
    cases i <;> cases j
    · rfl
    · let _ : Subsingleton Γ(X, P false ⊓ P true) :=
        hDis.symm ▸ inferInstanceAs (Subsingleton Γ(X, ⊥))
      exact Subsingleton.elim _ _
    · have h' : P true ⊓ P false = ⊥ := (inf_comm _ _).trans hDis
      let _ : Subsingleton Γ(X, P true ⊓ P false) :=
        h'.symm ▸ inferInstanceAs (Subsingleton Γ(X, ⊥))
      exact Subsingleton.elim _ _
    · rfl
  obtain ⟨r, hr, hrU⟩ := X.sheaf.existsUnique_gluing' P U (fun j => homOfLE (h j)) hC a hCompat
  have hR : f.app U r = b := by
    rw [← appIsoRestriction f U, ConcreteCategory.comp_apply]
    exact congrArg ((f.appIso (f ⁻¹ᵁ U)).hom) (hr false) |>.trans (Iso.inv_hom_id_apply _ _)
  refine ⟨r, ⟨hR, hr true⟩, fun r' hr' => hrU r' ?_⟩
  intro j
  cases j
  · apply (ConcreteCategory.bijective_of_isIso (f.appIso (f ⁻¹ᵁ U)).hom).injective
    change (f.appIso (f ⁻¹ᵁ U)).hom (X.presheaf.map (homOfLE (h false)).op r') =
      (f.appIso (f ⁻¹ᵁ U)).hom ((f.appIso (f ⁻¹ᵁ U)).inv b)
    rw [← ConcreteCategory.comp_apply, appIsoRestriction f U, Iso.inv_hom_id_apply]
    exact hr'.1
  · exact hr'.2

/-- The two actual clopen pieces jointly detect original regular functions. -/
theorem actualClopenCoefficient_ext (U : X.Opens) {a b : Γ(X, U)}
    (ha : f.app U a = f.app U b)
    (hb : res (inf_le_right : C f hc ⊓ U ≤ U) a =
      res (inf_le_right : C f hc ⊓ U ≤ U) b) : a = b := by
  have h₀ : f.app U (a - b) = 0 ∧ res (inf_le_right : C f hc ⊓ U ≤ U) (a - b) = 0 := by
    constructor
    · rw [map_sub, ha, sub_self]
    · rw [map_sub, hb, sub_self]
  have h₁ : f.app U 0 = 0 ∧ res (inf_le_right : C f hc ⊓ U ≤ U) 0 = 0 :=
    ⟨map_zero _, map_zero _⟩
  obtain ⟨_, _, h⟩ := actualClopenCoefficient_existsUnique f hc U 0
  exact sub_eq_zero.mp ((h _ h₀).trans (h _ h₁).symm)

end WP.AlgebraicGeometry.MarkedCurves
