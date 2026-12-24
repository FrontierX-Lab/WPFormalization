import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteOriginUnitCusp
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPCommonShapeWords

/-! The positively oriented original origin cusp uses the inverse of the
same signed physical boundary word at every angle in a fixed shape. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped MatrixGroups UpperHalfPlane
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation
open WP.V5.Brownian.BC.Geometry WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicModel.Axial.Classification
open WP.V5.Stage1.CuspFourier
open WP.V5.RootedHolonomy.PositiveFrame (project project_neg)
open WP.Geometry.HyperbolicMargulis (inFrame)
open WP.Geometry.HyperbolicCollar (diagonal_inverse_conjugate_unipotent)

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common VertexRoot FiniteForestCoding OpeningHead OriginLevelDictionary SideDevelopment

private theorem actual_finite_fold_addr_injective (t : FiniteTree) :
    Function.Injective (fun v : OpeningFoldIndex t => v.val.val) :=
  fun _ _ h => Subtype.ext (Subtype.ext h)

private theorem actual_finite_common_leaf_address {s : Shape} (x y : Coordinates s)
    (i : LeafIndex s) :
    (actualLeafIndexEquiv ⟨s, x⟩ i).val.val = (actualLeafIndexEquiv ⟨s, y⟩ i).val.val := by
  change (vertexIndexToAddress ⟨s, x⟩ (vertexPartitionEquiv s (.inr i))).val =
    (vertexIndexToAddress ⟨s, y⟩ (vertexPartitionEquiv s (.inr i))).val
  rcases vertexPartitionEquiv s (.inr i) with _ | _
  · rfl
  · rfl

private theorem actual_finite_shape_leaf_word_eq_of_address_match {s : Shape} (x y : Coordinates s)
    (a : FreeGroup (OpeningFoldIndex ⟨s, x⟩)) (b : FreeGroup (OpeningFoldIndex ⟨s, y⟩))
    (h : FreeGroup.map (fun v : OpeningFoldIndex ⟨s, x⟩ => v.val.val) a =
      FreeGroup.map (fun v : OpeningFoldIndex ⟨s, y⟩ => v.val.val) b) :
    (FreeGroup.freeGroupCongr (actualLeafIndexEquiv ⟨s, x⟩)).symm a =
      (FreeGroup.freeGroupCongr (actualLeafIndexEquiv ⟨s, y⟩)).symm b := by
  let f (i : LeafIndex s) := (actualLeafIndexEquiv ⟨s, x⟩ i).val.val
  have hf : Function.Injective f :=
    (actual_finite_fold_addr_injective ⟨s, x⟩).comp (actualLeafIndexEquiv ⟨s, x⟩).injective
  apply FreeGroup.map_injective hf
  have hMap (z : Coordinates s) (w : FreeGroup (OpeningFoldIndex ⟨s, z⟩)) :
      FreeGroup.map f ((FreeGroup.freeGroupCongr (actualLeafIndexEquiv ⟨s, z⟩)).symm w) =
        FreeGroup.map (fun v : OpeningFoldIndex ⟨s, z⟩ => v.val.val) w := by
    rw [FreeGroup.freeGroupCongr_symm,FreeGroup.freeGroupCongr_apply,FreeGroup.map.comp]
    have hF : f ∘ (actualLeafIndexEquiv ⟨s, z⟩).symm = fun v => v.val.val := by
      funext v
      have hv : f ((actualLeafIndexEquiv ⟨s, z⟩).symm v) =
          (actualLeafIndexEquiv ⟨s, z⟩ ((actualLeafIndexEquiv ⟨s, z⟩).symm v)).val.val :=
        actual_finite_common_leaf_address x z _
      exact hv.trans (congrArg (fun v : OpeningFoldIndex ⟨s, z⟩ => v.val.val)
        ((actualLeafIndexEquiv ⟨s, z⟩).apply_symm_apply v))
    rw [hF]
  rw [hMap,hMap]
  exact h

private theorem actual_finite_origin_generator_inverse_word (t : StrictFiniteTree 0)
    [Fintype (Vertex (.inl t.val))] (R : FiniteRealization t.val)
    (hFrame : R.cusps.atlas.scaling (R.cusps.labels (Fin.last (t.val.1.numLeaves + 1))) =
      finiteOriginUnitRootFrameSL t) :
    ∃ w : FreeGroup (OpeningFoldIndex t.val),
      FreeGroup.map (fun v : OpeningFoldIndex t.val => v.val.val) w =
        actualFiniteOrderedLeafWord t.val.1 [] * FreeGroup.of none ∧
      (R.cusps.peripheral.generator (Fin.last (t.val.1.numLeaves + 1)) : PSL2) =
        (finiteOriginFoldWords R.geometry w : PSL2)⁻¹ := by
  obtain ⟨w,_,hPeriod,hWord⟩ := actual_finite_origin_exact_ordered_period t R.geometry.atlas
  refine ⟨w,hWord,?_⟩
  let C := R.cusps
  let j := Fin.last (t.val.1.numLeaves + 1)
  let F := finiteRawOriginCornerFrame R.geometry.atlas (rootVertex (.inl t.val)) 0
  let S := finiteOriginScale t.val
  let M := diagonal (Real.log S)
  let P := finiteOriginUnitRootFrameSL t
  have hS : 0 < S := actual_finiteOriginScale_positive t
  have hP : project P = F * project M := by
    change project (finiteOriginRawRootFrameSL t * M) = _
    rw [project.map_mul]
    exact congrArg (fun v : PSL2 => v * project M) (finite_origin_raw_root_frame_projects t _)
  have hPositive : F⁻¹ * (openingFoldHom R.geometry.atlas 0 w)⁻¹ * F =
      originHorizontalTranslation S := by
    change F⁻¹ * openingFoldHom R.geometry.atlas 0 w * F =
      originHorizontalTranslation (-S) at hPeriod
    rw [←neg_neg S,originHorizontalTranslation_neg,←hPeriod]
    group
  have hUnit : M⁻¹ * unipotent S * M = unipotent 1 := by
    rw [diagonal_inverse_conjugate_unipotent]
    congr 1
    have he : Real.exp (Real.log S / 2) ^ 2 = S := by
      rw [pow_two,←Real.exp_add,show Real.log S / 2 + Real.log S / 2 = Real.log S by ring,
        Real.exp_log hS]
    rw [inv_pow,he,inv_mul_cancel₀ hS.ne']
  have hw : (project P)⁻¹ * (openingFoldHom R.geometry.atlas 0 w)⁻¹ * project P =
      project (unipotent 1) := by
    have hFactor : (F * project M)⁻¹ * (openingFoldHom R.geometry.atlas 0 w)⁻¹ *
        (F * project M) = (project M)⁻¹ *
          (F⁻¹ * (openingFoldHom R.geometry.atlas 0 w)⁻¹ * F) * project M := by group
    rw [hP,hFactor,hPositive]
    change (project M)⁻¹ * project (unipotent S) * project M = _
    simpa only [project.map_inv,project.map_mul] using congrArg project hUnit
  have hGen : (project P)⁻¹ * (C.peripheral.generator j : PSL2) * project P =
      project (unipotent 1) := by
    let _ := C.discrete
    let _ := C.free
    have hh := atlas_generator_signed_frame C.lift.group C.atlas (C.labels j)
    change C.atlas.scaling (C.labels j) = P at hFrame
    rw [hFrame] at hh
    have hQ : project (inFrame P (C.atlas.generator (C.labels j))) = project (unipotent 1) := by
      rcases hh with h | h
      · rw [h]
      · rw [h,project_neg]
    rw [C.generator_eq,←C.lift.projects]
    change (project P)⁻¹ * project (C.atlas.generator (C.labels j) : SL(2, ℝ)) * project P = _
    simpa only [inFrame,project.map_mul,project.map_inv] using hQ
  rw [finiteOriginFoldWords_coe]
  change (C.peripheral.generator j : PSL2) = _
  calc
    _ = project P * ((project P)⁻¹ * (C.peripheral.generator j : PSL2) * project P) *
        (project P)⁻¹ := by group
    _ = _ := by rw [hGen,←hw]; group

/-- The original normalized positive origin-cusp generator is mapped to
the corresponding original generator at every parameter of this shape. -/
theorem actual_finite_common_shape_representation_origin {s : Shape} (x y : Coordinates s)
    (hx : StrictAdmissible 0 s x) (hy : StrictAdmissible 0 s y)
    [Fintype (Vertex (.inl ⟨s, x⟩))] [Fintype (Vertex (.inl ⟨s, y⟩))]
    (R : FiniteRealization ⟨s, x⟩) (S : FiniteRealization ⟨s, y⟩)
    (hR : R.cusps.atlas.scaling (R.cusps.labels (Fin.last (s.numLeaves + 1))) =
      finiteOriginUnitRootFrameSL ⟨⟨s, x⟩, hx⟩)
    (hS : S.cusps.atlas.scaling (S.cusps.labels (Fin.last (s.numLeaves + 1))) =
      finiteOriginUnitRootFrameSL ⟨⟨s, y⟩, hy⟩) :
    (actualFiniteCommonShapeRepresentation x y R S).hom
      (R.cusps.peripheral.generator (Fin.last (s.numLeaves + 1))) =
      (S.cusps.peripheral.generator (Fin.last (s.numLeaves + 1)) : PSL2) := by
  obtain ⟨w,hW,hX⟩ := actual_finite_origin_generator_inverse_word ⟨⟨s, x⟩, hx⟩ R hR
  obtain ⟨v,hV,hY⟩ := actual_finite_origin_generator_inverse_word ⟨⟨s, y⟩, hy⟩ S hS
  let u := (FreeGroup.freeGroupCongr (actualLeafIndexEquiv ⟨s, x⟩)).symm w
  have hu : u = (FreeGroup.freeGroupCongr (actualLeafIndexEquiv ⟨s, y⟩)).symm v :=
    actual_finite_shape_leaf_word_eq_of_address_match x y w v (hW.trans hV.symm)
  have hU : actualFiniteShapeWordEquiv x R u⁻¹ =
      R.cusps.peripheral.generator (Fin.last (s.numLeaves + 1)) := by
    apply Subtype.ext
    simp only [actualFiniteShapeWordEquiv,MulEquiv.trans_apply,map_inv,u,MulEquiv.apply_symm_apply]
    exact hX.symm
  rw [←hU,actual_finite_common_shape_representation_word,hu]
  simp only [actualFiniteShapeWordEquiv,MulEquiv.trans_apply,map_inv,MulEquiv.apply_symm_apply]
  exact hY.symm

/-- The canonical non-origin labelled generators keep their original
leaf addresses under the fixed-shape deck change. -/
theorem actual_finite_common_shape_representation_terminal {s : Shape} (x y : Coordinates s)
    (R : FiniteRealization ⟨s, x⟩) (S : FiniteRealization ⟨s, y⟩)
    (hR : R.leafLabels = actualFiniteRootLeafLabels ⟨s, x⟩)
    (hS : S.leafLabels = actualFiniteRootLeafLabels ⟨s, y⟩)
    (j : Fin (s.numLeaves + 1)) :
    (actualFiniteCommonShapeRepresentation x y R S).hom (R.cusps.peripheral.generator j.castSucc) =
      (S.cusps.peripheral.generator j.castSucc : PSL2) := by
  let i (z : Coordinates s) := (actualLeafIndexEquiv ⟨s, z⟩).symm
    (actualFiniteRootLeafLabels ⟨s, z⟩ j)
  have hFixed : i x = i y := by
    simp only [i,actualFiniteRootLeafLabels,Equiv.trans_apply,Equiv.symm_apply_apply]
  have hX : actualFiniteShapeWordEquiv x R (FreeGroup.of (i x)) =
      R.cusps.peripheral.generator j.castSucc := by
    apply Subtype.ext
    rw [actual_finite_shape_word_equiv_leaf]
    change foldGenerator R.geometry.atlas (actualLeafIndexEquiv ⟨s, x⟩ (i x)).val =
      (R.cusps.peripheral.generator j.castSucc : PSL2)
    dsimp only [i]
    rw [Equiv.apply_symm_apply,←hR]
    exact (R.leaf_generator j).symm
  rw [←hX,actual_finite_common_shape_representation_word,hFixed,
    actual_finite_shape_word_equiv_leaf]
  change foldGenerator S.geometry.atlas (actualLeafIndexEquiv ⟨s, y⟩ (i y)).val =
    (S.cusps.peripheral.generator j.castSucc : PSL2)
  dsimp only [i]
  rw [Equiv.apply_symm_apply,←hS]
  exact (S.leaf_generator j).symm

/-- The literal original ordered boundary word is exactly the inverse of the
positively oriented named origin generator. -/
theorem actual_finite_origin_ordered_period_peripheral_inv (t : StrictFiniteTree 0)
    [Fintype (Vertex (.inl t.val))] (R : FiniteRealization t.val)
    (hFrame : R.cusps.atlas.scaling (R.cusps.labels (Fin.last (t.val.1.numLeaves + 1))) =
      finiteOriginUnitRootFrameSL t)
    (w : FreeGroup (OpeningFoldIndex t.val))
    (hWord : FreeGroup.map (fun v : OpeningFoldIndex t.val => v.val.val) w =
      actualFiniteOrderedLeafWord t.val.1 [] * FreeGroup.of none) :
    finiteOriginFoldWords R.geometry w =
      (R.cusps.peripheral.generator (Fin.last (t.val.1.numLeaves + 1)))⁻¹ := by
  obtain ⟨v,hv,hOrigin⟩ := actual_finite_origin_generator_inverse_word t R hFrame
  have he : v = w := FreeGroup.map_injective (actual_finite_fold_addr_injective t.val)
    (hv.trans hWord.symm)
  subst v
  apply Subtype.ext
  change (finiteOriginFoldWords R.geometry w : PSL2) =
    (R.cusps.peripheral.generator (Fin.last (t.val.1.numLeaves + 1)) : PSL2)⁻¹
  rw [hOrigin,inv_inv]

end WP.V5.Brownian.BC.FiniteForestGeometry
