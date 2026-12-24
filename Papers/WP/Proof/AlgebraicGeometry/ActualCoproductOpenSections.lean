import Papers.WP.Proof.AlgebraicGeometry.ActualSchemeCofanGlobalSections

/-! Structure sections on an actual open in a disjoint union of schemes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

variable {ι : Type} (N : ι → Scheme.{0}) (U : (∐ N).Opens)

private abbrev componentOpen (i : ι) := Sigma.ι N i ⁻¹ᵁ U
private abbrev componentInclusion (i : ι) : (componentOpen N U i).toScheme ⟶ U.toScheme :=
  (Sigma.ι N i).resLE U (componentOpen N U i) le_rfl

private theorem componentOpen_cofan :
    Nonempty (IsColimit (Cofan.mk U.toScheme (componentInclusion N U))) := by
  let : ∀ i, IsOpenImmersion (componentInclusion N U i) := fun i => by
    let : IsOpenImmersion (Sigma.ι N i) :=
      inferInstanceAs (IsOpenImmersion ((sigmaOpenCover N).f i))
    change IsOpenImmersion ((Sigma.ι N i).resLE U ((Sigma.ι N i) ⁻¹ᵁ U) le_rfl)
    rw [Scheme.Hom.resLE_eq_morphismRestrict]
    infer_instance
  apply nonempty_isColimit_cofanMk_of
  · apply eq_top_iff.mpr
    intro x _
    let y := (sigmaMk N).symm x.val
    have hy : Sigma.ι N y.1 y.2 = x.val := by
      rw [← sigmaMk_mk]
      exact (sigmaMk N).apply_symm_apply x.val
    have hyU : y.2 ∈ componentOpen N U y.1 := by
      change Sigma.ι N y.1 y.2 ∈ U
      exact hy.symm ▸ x.property
    refine Opens.mem_iSup.mpr ⟨y.1, ⟨⟨y.2, hyU⟩, Subtype.ext ?_⟩⟩
    rw [Scheme.Hom.coe_resLE_apply]
    exact hy
  · intro i j hij
    change Disjoint (componentInclusion N U i).opensRange (componentInclusion N U j).opensRange
    rw [disjoint_iff, Opens.ext_iff]
    change Set.range (componentInclusion N U i) ⊓ Set.range (componentInclusion N U j) = ⊥
    apply (Set.disjoint_left.mpr ?_).eq_bot
    rintro z ⟨x, hx⟩ ⟨y, hy⟩
    have h₁ := congrArg Subtype.val hx
    have h₂ := congrArg Subtype.val hy
    rw [Scheme.Hom.coe_resLE_apply] at h₁ h₂
    have hPair := (sigmaι_eq_iff N i j x.val y.val).mp (h₁.trans h₂.symm)
    exact hij (congrArg Sigma.fst hPair)

/-- Sections on an open of the disjoint union are the product of the
sections on its actual inverse images in the component schemes. -/
def actualCoproductOpenSectionsEquiv :
    Γ(∐ N, U) ≃+* (∀ i, Γ(N i, componentOpen N U i)) :=
  U.topIso.symm.commRingCatIsoToRingEquiv.trans
    ((actualSchemeCofanGlobalSectionsEquiv (componentInclusion N U)
      (componentOpen_cofan N U).some).trans
      (RingEquiv.piCongrRight fun i => (componentOpen N U i).topIso.commRingCatIsoToRingEquiv))

@[simp] theorem actualCoproductOpenSectionsEquiv_apply (s : Γ(∐ N, U)) (i : ι) :
    actualCoproductOpenSectionsEquiv N U s i = (Sigma.ι N i).app U s := by
  change (U.topIso.inv ≫ (componentInclusion N U i).appTop ≫
    (componentOpen N U i).topIso.hom) s = _
  rewrite [Scheme.Hom.appTop, Scheme.Hom.resLE_app_top]
  simp only [Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc,
    Category.comp_id, Scheme.Hom.appLE_eq_app]

end WP.AlgebraicGeometry.MarkedCurves
