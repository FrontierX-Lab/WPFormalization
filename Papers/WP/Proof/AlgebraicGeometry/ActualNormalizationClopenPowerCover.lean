import Papers.WP.Proof.AlgebraicGeometry.ActualClopenPositivePowerCover
import Papers.WP.Proof.AlgebraicGeometry.ActualGenericStalkNormalizationComponents

/-! The geometric normalization is genuinely the finite clopen
decomposition into the original normalized irreducible components. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Function

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
  [IsReduced X] [IsNoetherian X] (q : X ⟶ Spec (CommRingCat.of K))
  [LocallyOfFiniteType q] {n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X)

private abbrev N (j : Fin (n + 1)) :=
  actualIntegralSchemeNormalization (actualReducedCurveComponent (e j))
private abbrev E := actualGenericStalkNormalization_componentsIso e q
private abbrev C := (actualGenericStalkCoproductMap X).normalization

/-- The exact inclusion of one true normalized component into the
original normalization. -/
abbrev actualNormalizationComponentι (j : Fin (n + 1)) : N e j ⟶ C (X := X) :=
  Sigma.ι (N e) j ≫ (E q e).inv

instance (j : Fin (n + 1)) : IsOpenImmersion (actualNormalizationComponentι q e j) :=
  inferInstanceAs (IsOpenImmersion (Sigma.ι (N e) j ≫ (E q e).inv))

/-- Each genuine normalized component is also closed in the original
normalization. -/
theorem actualNormalizationComponentι_isClosed_range (j : Fin (n + 1)) :
    IsClosed (Set.range (actualNormalizationComponentι q e j)) := by
  let z := (E q e).inv
  have h : Set.range (actualNormalizationComponentι q e j) =
      z '' Set.range (Sigma.ι (N e) j) := by
    change Set.range (z ∘ Sigma.ι (N e) j) = _
    exact Set.range_comp _ _
  rw [h]
  exact z.isClosedMap _ (actualSchemeCoproduct_isClosed_range_injection (Y := N e) j)

/-- Every point of the true normalization lies on an actual normalized
component. -/
theorem actualNormalizationComponentι_iSup_opensRange :
    (⨆ j, (actualNormalizationComponentι q e j).opensRange) = ⊤ := by
  apply eq_top_iff.mpr
  intro x _
  let y := (E q e).hom x
  have hCover : (⨆ j, (Sigma.ι (N e) j).opensRange) = ⊤ :=
    (sigmaOpenCover (N e)).iSup_opensRange
  obtain ⟨j, t, ht⟩ := Opens.mem_iSup.mp (hCover.symm ▸ Opens.mem_top y)
  refine Opens.mem_iSup.mpr ⟨j, ⟨t, ?_⟩⟩
  rw [Scheme.Hom.comp_apply, ht]
  change ((E q e).hom ≫ (E q e).inv) x = x
  rw [Iso.hom_inv_id]
  rfl

/-- Distinct true normalized components are disjoint as actual open
subschemes of the normalization. -/
theorem actualNormalizationComponentι_pairwise_disjoint :
    Pairwise (Disjoint on fun j => (actualNormalizationComponentι q e j).opensRange) := by
  intro i j hij
  change Disjoint (actualNormalizationComponentι q e i).opensRange
    (actualNormalizationComponentι q e j).opensRange
  rw [← Opens.coe_disjoint, Set.disjoint_left]
  intro x hi hj
  obtain ⟨y, hy⟩ := hi
  obtain ⟨z, hz⟩ := hj
  have he : Sigma.ι (N e) i y = Sigma.ι (N e) j z :=
    (E q e).inv.isOpenEmbedding.injective (hy.trans hz.symm)
  exact Set.disjoint_left.mp (Opens.coe_disjoint.mpr
    (disjoint_opensRange_sigmaι (N e) i j hij)) ⟨y, rfl⟩ ⟨z, he.symm⟩

/-- The literal component inclusion into the normalization followed by
its structural map is the original normalized component map. -/
theorem actualNormalizationComponentι_comp_normalization (j : Fin (n + 1)) :
    actualNormalizationComponentι q e j ≫ (actualGenericStalkCoproductMap X).fromNormalization =
      actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j)) ≫
        actualReducedCurveComponentι (e j) := by
  rw [← actualGenericStalkNormalization_componentsIso_over e q, Category.assoc,
    Iso.inv_hom_id_assoc]
  exact Sigma.ι_comp_desc _ _

end WP.AlgebraicGeometry.MarkedCurves
