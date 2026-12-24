import Papers.WP.Proof.AlgebraicGeometry.ActualDisjointOpenSectionProduct

/-! The original normalization sections split into the chosen clopen component
and its actual complementary open. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X Y : Scheme.{0}} (f : Y ⟶ X) [IsOpenImmersion f]
  (hc : IsClosed (Set.range f)) (U : X.Opens)

private abbrev C := actualClopenComplement f hc ⊓ U

private abbrev restrictPair : Γ(X, U) →+* Γ(Y, f ⁻¹ᵁ U) × Γ(X, C f hc U) :=
  (f.app U).hom.prod (X.presheaf.map (homOfLE (inf_le_right : C f hc U ≤ U)).op).hom

set_option maxHeartbeats 2100000 in
-- Recover original functions from the actual complementary section and the section on the branch.
/-- The original restriction ring map is the product of restrictions on the two clopen pieces. -/
def actualClopenSectionRingProduct : Γ(X, U) ≃+* Γ(Y, f ⁻¹ᵁ U) × Γ(X, C f hc U) := by
  refine RingEquiv.ofBijective (restrictPair f hc U) ⟨?_, ?_⟩
  · intro r s h
    exact actualClopenCoefficient_ext f hc U (congrArg Prod.fst h) (congrArg Prod.snd h)
  · intro x
    let V : Bool → X.Opens
      | false => f ''ᵁ (f ⁻¹ᵁ U)
      | true => C f hc U
    let hV (i : Bool) : V i ≤ U := by
      cases i
      · exact f.image_preimage_le U
      · exact inf_le_right
    have hCover : U ≤ iSup V := by
      intro y hy
      by_cases h : y ∈ Set.range f
      · refine Opens.mem_iSup.mpr ⟨false, ?_⟩
        change y ∈ f ''ᵁ (f ⁻¹ᵁ U)
        rw [f.image_preimage_eq_opensRange_inf]
        exact ⟨h, hy⟩
      · exact Opens.mem_iSup.mpr ⟨true, h, hy⟩
    have hDis : Disjoint (V false) (V true) := by
      apply disjoint_iff.mpr
      apply bot_unique
      intro y hy
      change y ∈ (f ''ᵁ (f ⁻¹ᵁ U)) ⊓ C f hc U at hy
      rw [f.image_preimage_eq_opensRange_inf] at hy
      exact hy.2.1 hy.1.1
    have hPair : Pairwise (fun i j => Disjoint (V i) (V j)) := by
      intro i j hij
      cases i <;> cases j
      · exact (hij rfl).elim
      · exact hDis
      · exact hDis.symm
      · exact (hij rfl).elim
    let a : ∀ i, Γ(X, V i)
      | false => (f.appIso (f ⁻¹ᵁ U)).inv x.1
      | true => x.2
    let E := actualDisjointOpenSectionProduct U V hV hCover hPair
    let r := E.symm a
    have hr : E r = a := E.apply_symm_apply a
    refine ⟨r, Prod.ext ?_ (congrFun hr true)⟩
    apply (ConcreteCategory.bijective_of_isIso (f.appIso (f ⁻¹ᵁ U)).inv).injective
    have hf : (f.appIso (f ⁻¹ᵁ U)).inv (f.app U r) =
        X.presheaf.map (homOfLE (hV false)).op r :=
      ConcreteCategory.congr_hom (f.app_appIso_inv U) r
    exact hf.trans (congrFun hr false)

end WP.AlgebraicGeometry.MarkedCurves
