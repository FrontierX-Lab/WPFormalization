import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestCutComponentReadout

/-! Read the exact retained patch vertex of an original selected component
by its finite address. Neither its identity nor its multiplicity depends
on an extra geometry field. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteForestCoding

open Common VertexRoot CyclicReroot ComponentPruning ComponentPatch ComponentOriginal
open WP.V5.Brownian.BC.Geometry

theorem rootHead_original_interior_readout (t : FiniteTree) (θ : ℝ)
    (ht : StrictAdmissible θ t.1 t.2) (v : Vertex (.inl t))
    (hv : blobProjection (.inl t) v =
      blobProjection (.inl t) (vertexIndexEquiv t (.inr (nodeRootIndex t.1)))) :
    let a := decode t.1 t.2
    ∃! k : InteriorIndex (rootHeadPatch a), (originalInteriorMap a k).val = v.val := by
  let a := decode t.1 t.2
  let hPack : packAngleTree a = t := pack_decode t.1 t.2
  let E := castFiniteVertex hPack
  let w := E.symm v
  have hHead : E (headVertex a) = vertexIndexEquiv t (.inr (nodeRootIndex t.1)) := by
    apply Subtype.ext
    change (castFiniteVertex hPack (headVertex a)).val = _
    rw [castFiniteVertex_val,actual_vertexIndex_val]
    change some [] = some (nodeAddress t.1 (nodeRootIndex t.1))
    rw [nodeRoot_address]
  have hProjection : blobProjection (.inl (packAngleTree a)) w =
      blobProjection (.inl (packAngleTree a)) (headVertex a) := by
    apply (castFinite_blobEquality hPack _ _).mpr
    change blobProjection (.inl t) (E (E.symm v)) = blobProjection (.inl t) (E (headVertex a))
    rwa [E.apply_symm_apply,hHead]
  have hPositive : allPositive a := strict_decode_allPositive t.1 θ t.2 ht
  have hRange : w ∈ Set.range (originalInteriorMap a) := by
    rw [originalInteriorMap_range a hPositive]
    exact hProjection
  have hVal : w.val = v.val := by
    have hEq := congrArg Subtype.val (E.apply_symm_apply v)
    rwa [show (E w).val = w.val from castFiniteVertex_val hPack w] at hEq
  obtain ⟨i,hi⟩ := hRange
  refine ⟨i,(congrArg Subtype.val hi).trans hVal,?_⟩
  intro j hj
  apply originalInteriorMap_injective a
  apply Subtype.ext
  exact hj.trans (hVal.symm.trans (congrArg Subtype.val hi).symm)

theorem incomingCut_original_interior_readout (t : FiniteTree) (hx : StrictAdmissible 0 t.1 t.2)
    (hn : noRightCubicAngles t) (i : NodeIndex t.1) (hi : parentCut t i)
    (v : Vertex (.inl t))
    (hv : blobProjection (.inl t) v = blobProjection (.inl t) (vertexIndexEquiv t (.inr i))) :
    let d := (incomingCutHalves t i).1
    let a := decode d.1 d.2
    ∃! k : InteriorIndex (rootHeadPatch a),
      ∃ j : NodeIndex d.1, incomingCutVertexEquiv t i ((vertexIndexEquiv t).symm v) = .inl j ∧
        (originalInteriorMap a k).val = (vertexIndexEquiv d (.inr j)).val := by
  let d := (incomingCutHalves t i).1
  obtain ⟨hD,_⟩ := nodeCutCoordinates_strict_halfType t.1 t.2 hx hn i hi
  obtain ⟨j,hj,hBlob⟩ := incomingCutComponent_stays_down t hx hn i hi v hv
  obtain ⟨k,hk,hOnly⟩ := rootHead_original_interior_readout d (Real.pi / 2) hD _ hBlob
  refine ⟨k,⟨j,hj,hk⟩,?_⟩
  rintro k' ⟨j',hj',hk'⟩
  apply hOnly
  have he : j = j' := Sum.inl.inj (hj.symm.trans hj')
  rwa [he]

end WP.V5.Brownian.BC.FiniteForestCoding
