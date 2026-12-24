import Papers.WP.Proof.AlgebraicGeometry.ActualAffineGenericPointTotalQuotient

/-! The exact canonical source consisting of all generic stalk spectra
restricts to the canonical generic source on any original open scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open scoped Function

namespace WP.AlgebraicGeometry.MarkedCurves

/-- The actual spectrum of the original local ring of a component at
its true generic point. -/
abbrev actualGenericStalkSpec (X : Scheme.{0}) (x : genericPoints X) :=
  Spec (X.presheaf.stalk x.val)

/-- The coproduct of the actual generic stalks maps to the original
scheme by its canonical stalk maps. -/
abbrev actualGenericStalkCoproductMap (X : Scheme.{0}) : (∐ actualGenericStalkSpec X) ⟶ X :=
  Sigma.desc fun x ↦ X.fromSpecStalk x.val

private theorem genericPoints_open_iff {U X : Scheme.{0}}
    (i : U ⟶ X) [IsOpenImmersion i] (x : U) :
    i x ∈ genericPoints X ↔ x ∈ genericPoints U := by
  constructor
  · intro h
    change closure {x} ∈ irreducibleComponents U
    rw [i.isOpenEmbedding.closure_eq_preimage_closure_image, Set.image_singleton]
    exact preimage_mem_irreducibleComponents h i.isOpenEmbedding
      ⟨i x, subset_closure (Set.mem_singleton (i x)), ⟨x, rfl⟩⟩
  · intro h
    obtain ⟨Z, hZ, hxZ⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
      (closure {i x}) (isIrreducible_singleton.closure)
    have hx : i x ∈ Z := hxZ (subset_closure (Set.mem_singleton _))
    have hPre := preimage_mem_irreducibleComponents hZ i.isOpenEmbedding ⟨i x, hx, x, rfl⟩
    have hLe : closure {x} ⊆ i ⁻¹' Z := by
      rw [i.isOpenEmbedding.closure_eq_preimage_closure_image, Set.image_singleton]
      exact Set.preimage_mono hxZ
    have hEq : i ⁻¹' Z = closure {x} := (h.2 hPre.1 hLe).antisymm hLe
    have hDense : closure (i '' (i ⁻¹' Z)) = Z :=
      closure_image_preimage_of_isPreirreducible i i.isOpenEmbedding.isOpenMap Z ⟨x, hx⟩
        hZ.1.2 (isClosed_of_mem_irreducibleComponents _ hZ)
    have hImage : closure (i '' (closure {x})) = closure {i x} := by
      rw [closure_image_closure i.continuous, Set.image_singleton]
    change closure {i x} ∈ irreducibleComponents X
    rw [← hImage, ← hEq, hDense]
    exact hZ

variable {U X : Scheme.{0}} (i : U ⟶ X) [IsOpenImmersion i]

private abbrev genericMap (x : genericPoints U) : genericPoints X :=
  ⟨i x.val, (genericPoints_open_iff i x.val).mpr x.property⟩

private abbrev genericSourceSummandMap (x : genericPoints U) :
    actualGenericStalkSpec U x ⟶ ∐ actualGenericStalkSpec X :=
  Spec.map (i.stalkMap x.val) ≫ Sigma.ι (actualGenericStalkSpec X) (genericMap i x)

/-- The actual map from the open subscheme's generic source to the
original generic source. -/
abbrev actualGenericStalkCoproductOpenMap :
    (∐ actualGenericStalkSpec U) ⟶ ∐ actualGenericStalkSpec X :=
  Sigma.desc (genericSourceSummandMap i)

private theorem genericSourceSummandMap_range (x : genericPoints U) :
    Set.range (genericSourceSummandMap i x) =
      Set.range (Sigma.ι (actualGenericStalkSpec X) (genericMap i x)) := by
  change Set.range ((Sigma.ι (actualGenericStalkSpec X) (genericMap i x)) ∘
    Spec.map (i.stalkMap x.val)) = _
  exact (Spec.map (i.stalkMap x.val)).surjective.range_comp _

private instance genericStalkCoproductOpenMap_open :
    IsOpenImmersion (actualGenericStalkCoproductOpenMap i) := by
  let _ (x : genericPoints U) : IsOpenImmersion (genericSourceSummandMap i x) :=
    IsOpenImmersion.comp _ _
  apply isOpenImmersion_sigmaDesc
  intro x y hxy
  have hxy' : genericMap i x ≠ genericMap i y := by
    intro h
    exact hxy (Subtype.ext (i.isOpenEmbedding.injective (congrArg Subtype.val h)))
  change Disjoint (Set.range (genericSourceSummandMap i x))
    (Set.range (genericSourceSummandMap i y))
  rw [genericSourceSummandMap_range i, genericSourceSummandMap_range i]
  exact Opens.coe_disjoint.mpr (disjoint_opensRange_sigmaι _ _ _ hxy')

set_option maxHeartbeats 1000000 in
-- The two indexed coproduct projections are kept at their original source schemes.
private theorem genericStalkCoproductOpen_comm :
    actualGenericStalkCoproductOpenMap i ≫ actualGenericStalkCoproductMap X =
      actualGenericStalkCoproductMap U ≫ i := by
  apply Sigma.hom_ext
  intro x
  let A := actualGenericStalkSpec U
  let B := actualGenericStalkSpec X
  let a := actualGenericStalkCoproductOpenMap i
  let b := actualGenericStalkCoproductMap X
  let c := actualGenericStalkCoproductMap U
  have ha : Sigma.ι A x ≫ a = genericSourceSummandMap i x := Sigma.ι_comp_desc _ _
  have hb : Sigma.ι B (genericMap i x) ≫ b = X.fromSpecStalk (i x.val) :=
    Sigma.ι_comp_desc _ _
  have hc : Sigma.ι A x ≫ c = U.fromSpecStalk x.val := Sigma.ι_comp_desc _ _
  change Sigma.ι A x ≫ a ≫ b = Sigma.ι A x ≫ c ≫ i
  rw [← Category.assoc, ← Category.assoc, ha, hc]
  change Spec.map (i.stalkMap x.val) ≫ Sigma.ι B (genericMap i x) ≫ b = _
  rw [hb]
  exact Scheme.SpecMap_stalkMap_fromSpecStalk i

private theorem genericStalkCoproductMap_summand_apply [IsReduced X] (x : genericPoints X)
    (z : actualGenericStalkSpec X x) :
    actualGenericStalkCoproductMap X (Sigma.ι (actualGenericStalkSpec X) x z) = x.val := by
  let _ : Field (X.presheaf.stalk x.val) :=
    (isField_stalk_of_closure_mem_irreducibleComponents X _ x.property).toField
  have : Subsingleton ↥(actualGenericStalkSpec X x) :=
    PrimeSpectrum.subsingleton_iff_isField_of_isReduced.mpr (Field.toIsField _)
  change (Sigma.ι (actualGenericStalkSpec X) x ≫ actualGenericStalkCoproductMap X) z = x.val
  rw [actualGenericStalkCoproductMap, Sigma.ι_comp_desc,
    Subsingleton.elim z (IsLocalRing.closedPoint (X.presheaf.stalk x.val))]
  exact X.fromSpecStalk_closedPoint

set_option maxHeartbeats 1500000 in
-- Use the exact underlying original positions of the generic points.
/-- Restriction of the original generic stalk coproduct to any actual
open subscheme is exactly the genuine pullback square. -/
theorem actualGenericStalkCoproductOpen_isPullback [IsReduced X] :
    IsPullback (actualGenericStalkCoproductMap U) (actualGenericStalkCoproductOpenMap i) i
      (actualGenericStalkCoproductMap X) := by
  let f := actualGenericStalkCoproductMap X
  let j := actualGenericStalkCoproductOpenMap i
  refine IsOpenImmersion.isPullback _ _ _ _ (genericStalkCoproductOpen_comm i) ?_
  ext z
  change f z ∈ Set.range i ↔ z ∈ Set.range j
  constructor
  · intro h
    obtain ⟨x, z, rfl⟩ := (sigmaOpenCover (actualGenericStalkSpec X)).exists_eq z
    change f (Sigma.ι (actualGenericStalkSpec X) x z) ∈ Set.range i at h
    rw [genericStalkCoproductMap_summand_apply] at h
    obtain ⟨y, hy⟩ := h
    let y' : genericPoints U := ⟨y, (genericPoints_open_iff i y).mp (hy.symm ▸ x.property)⟩
    have hxy : genericMap i y' = x := Subtype.ext hy
    have hz : Sigma.ι (actualGenericStalkSpec X) x z ∈
        Set.range (Sigma.ι (actualGenericStalkSpec X) (genericMap i y')) := by
      rw [hxy]
      exact ⟨z, rfl⟩
    rw [← genericSourceSummandMap_range i] at hz
    obtain ⟨w, hw⟩ := hz
    use Sigma.ι (actualGenericStalkSpec U) y' w
    change (Sigma.ι (actualGenericStalkSpec U) y' ≫ j) w = _
    have hj : Sigma.ι (actualGenericStalkSpec U) y' ≫ j = genericSourceSummandMap i y' :=
      Sigma.ι_comp_desc _ _
    rw [hj]
    exact hw
  · rintro ⟨y, rfl⟩
    refine ⟨actualGenericStalkCoproductMap U y, ?_⟩
    exact congrArg (fun v : (∐ actualGenericStalkSpec U) ⟶ X ↦ v y)
      (genericStalkCoproductOpen_comm i).symm

end WP.AlgebraicGeometry.MarkedCurves
