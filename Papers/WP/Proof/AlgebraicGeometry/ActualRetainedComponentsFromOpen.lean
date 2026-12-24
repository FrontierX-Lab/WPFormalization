import Papers.WP.Proof.AlgebraicGeometry.ActualNodalComponentSmoothPoint
import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion

/-! The unchanged open of the original contraction pairs its retained generic
points with all the actual generic points of the unmarked image. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

set_option maxHeartbeats 2700000 in
-- Keep the actual opens and both restriction maps explicit through the chart comparison.
/-- A surjective comparison with singleton fibres and actual open immersion charts
over the chosen open restricts to an isomorphism on that open. -/
theorem actualRestrict_isIso_of_injectiveOn_and_localOpen {X Y : Scheme.{0}}
    (f : X ⟶ Y) [Surjective f] (V : Y.Opens)
    (hInj : Set.InjOn f ((f ⁻¹ᵁ V) : Set X))
    (hLocal : ∀ x : X, f x ∈ V → ∃ U : X.Opens, x ∈ U ∧ IsOpenImmersion (U.ι ≫ f)) :
    IsIso (f ∣_ V) := by
  let P := f ⁻¹ᵁ V
  let g := f ∣_ V
  refine (isIso_iff_isOpenImmersion_and_surjective g).mpr ⟨?_, ?_⟩
  · apply IsOpenImmersion.of_forall_source_exists g
    · intro x y h
      have hxy : f x.val = f y.val := (morphismRestrict_base_coe f V x).symm.trans
        ((congrArg Subtype.val h).trans (morphismRestrict_base_coe f V y))
      exact Subtype.ext (hInj x.property y.property hxy)
    · intro x
      obtain ⟨U, hx, hU⟩ := hLocal x.val x.property
      let Q := U.ι ⁻¹ᵁ P
      let a := Q.ι ≫ U.ι
      let _ : IsOpenImmersion a := inferInstanceAs (IsOpenImmersion (Q.ι ≫ U.ι))
      have hRange : Set.range a ⊆ Set.range P.ι := by
        rintro _ ⟨y, rfl⟩
        rw [Scheme.Opens.range_ι]
        exact y.property
      let i := IsOpenImmersion.lift P.ι a hRange
      have hi : i ≫ P.ι = a := IsOpenImmersion.lift_fac _ _ _
      let _ : IsOpenImmersion i :=
        inferInstanceAs (IsOpenImmersion (IsOpenImmersion.lift P.ι a hRange))
      let y : Q.toScheme := ⟨⟨x.val, hx⟩, x.property⟩
      have hy : i y = x := Subtype.ext (congrArg (fun t : Q.toScheme ⟶ X => t y) hi)
      let _ : IsOpenImmersion (U.ι ≫ f) := hU
      have hEq : (i ≫ g) ≫ V.ι = Q.ι ≫ (U.ι ≫ f) := by
        rw [Category.assoc, morphismRestrict_ι, ← Category.assoc i, hi]
        exact Category.assoc _ _ _
      let _ : IsOpenImmersion ((i ≫ g) ≫ V.ι) := hEq.symm ▸ inferInstance
      exact ⟨Q.toScheme, i, inferInstance, ⟨y, hy⟩, IsOpenImmersion.of_comp (i ≫ g) V.ι⟩
  · exact MorphismProperty.of_isPullback (isPullback_morphismRestrict f V).flip inferInstance

private theorem generic_open_iff {U X : Scheme.{0}}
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

private theorem generic_off_other_component {X : Scheme.{0}}
    (A B : IrreducibleComponent X) (h : A ≠ B) : (genericPoints.ofComponent A).val ∉ B.val := by
  intro hb
  have hSub : A.val ⊆ B.val := ((genericPoints.isGenericPoint_ofComponent A).mem_closed_set_iff
    (isClosed_of_mem_irreducibleComponents _ B.property)).mp hb
  exact h (Subtype.ext (hSub.antisymm (A.property.2 B.property.1 hSub)))

set_option maxHeartbeats 3600000 in
-- Construct the actual generic points through the inverse of the original open comparison.
/-- The literal open comparison induces a bijection from the original
retained components, and carries their actual generic points to the new ones. -/
theorem exists_actualRetainedComponents_of_complementIso {X Y : Scheme.{0}} (f : X ⟶ Y)
    (W : Y.Opens) [IsIso (f ∣_ W)] (hTarget : ∀ y : genericPoints Y, y.val ∈ W)
    {n : ℕ} (e : Fin (n + 1 + 1) ≃ IrreducibleComponent X) (j : Fin (n + 1 + 1))
    (hSource : ∀ x : X, f x ∈ W ↔ x ∉ (e j).val) :
    ∃ e' : Fin (n + 1) ≃ IrreducibleComponent Y, ∀ i,
      f (genericPoints.ofComponent (e (j.succAbove i))).val =
        (genericPoints.ofComponent (e' i)).val := by
  let U := f ⁻¹ᵁ W
  let a := U.ι
  let b := (f ∣_ W) ≫ W.ι
  let _ : IsOpenImmersion a := inferInstanceAs (IsOpenImmersion U.ι)
  let _ : IsOpenImmersion b := inferInstanceAs (IsOpenImmersion ((f ∣_ W) ≫ W.ι))
  let old (i : Fin (n + 1)) := genericPoints.ofComponent (e (j.succAbove i))
  have ho (i : Fin (n + 1)) : (old i).val ∈ U :=
    (hSource _).mpr (generic_off_other_component _ _
      (fun h => Fin.succAbove_ne j i (e.injective h)))
  let lift (i : Fin (n + 1)) : genericPoints U.toScheme :=
    ⟨⟨(old i).val, ho i⟩, (generic_open_iff a _).mp (old i).property⟩
  let tgt (i : Fin (n + 1)) : genericPoints Y :=
    ⟨b (lift i).val, (generic_open_iff b _).mpr (lift i).property⟩
  have hRead (i : Fin (n + 1)) : (tgt i).val = f (old i).val :=
    congrArg (fun k : U.toScheme ⟶ Y => k (lift i).val) (morphismRestrict_ι f W)
  have hInj : Function.Injective tgt := by
    intro i k h
    apply j.succAbove_right_injective
    apply e.injective
    apply (genericPoints.equiv (α := ↥X)).symm.injective
    apply Subtype.ext
    have hb : b (lift i).val = b (lift k).val := congrArg (fun z : genericPoints Y => z.val) h
    change (old i).val = (old k).val
    exact congrArg (fun z : U.toScheme => z.val) (b.isOpenEmbedding.injective hb)
  have hSurj : Function.Surjective tgt := by
    intro y
    let z : W.toScheme := ⟨y.val, hTarget y⟩
    let x := (asIso (f ∣_ W)).inv z
    have hx : b x = y.val := by
      change ((asIso (f ∣_ W)).inv ≫ (asIso (f ∣_ W)).hom ≫ W.ι) z = y.val
      rw [Iso.inv_hom_id_assoc]
      rfl
    let x₀ : genericPoints U.toScheme := ⟨x, (generic_open_iff b _).mp (hx.symm ▸ y.property)⟩
    let x₁ : genericPoints X := ⟨a x, (generic_open_iff a _).mpr x₀.property⟩
    let k := e.symm (genericPoints.component x₁)
    have hk : k ≠ j := by
      intro h
      have hEk : e j = genericPoints.component x₁ := by
        rw [← h]
        exact e.apply_symm_apply _
      have hmem : x₁.val ∈ (e j).val := by
        rw [hEk]
        exact subset_closure (Set.mem_singleton _)
      exact (hSource x₁.val).mp x.property hmem
    obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hk
    have hOld : old i = x₁ := by
      dsimp only [old]
      rw [hi]
      change genericPoints.ofComponent (e (e.symm (genericPoints.component x₁))) = x₁
      rw [Equiv.apply_symm_apply, genericPoints.ofComponent_component]
    have hLift : (lift i).val = x := by
      apply Subtype.ext
      change (old i).val = x₁.val
      exact congrArg (fun z : genericPoints X => z.val) hOld
    exact ⟨i, Subtype.ext ((congrArg b hLift).trans hx)⟩
  let E := (Equiv.ofBijective tgt ⟨hInj, hSurj⟩).trans (genericPoints.equiv (α := ↥Y))
  refine ⟨E, fun i => ?_⟩
  change f (old i).val = (genericPoints.ofComponent (genericPoints.component (tgt i))).val
  rw [genericPoints.ofComponent_component, hRead]

/-- A nodal contracted point is disjoint from every actual generic point
of a component of the target field curve. -/
theorem actualGenericPoints_avoid_nonsmooth {K : Type} [Field K] {Y : Scheme.{0}}
    (q : Y ⟶ Spec (CommRingCat.of K)) (h : AtWorstNodal q) (z : Y)
    (hz : ¬ SmoothAt q z) (y : genericPoints Y) : y.val ≠ z := by
  intro he
  have hs := actualNodal_componentGenericPoint_smoothAt q h
    (genericPoints.component y).property (genericPoints.isGenericPoint y)
  exact hz (he ▸ hs)

end WP.AlgebraicGeometry.MarkedCurves
