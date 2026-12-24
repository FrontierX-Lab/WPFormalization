import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestDownCrop

/-! The literal sewn halves of an original black incoming chart
determine its exact patch angles and every complete child. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteForestCoding

open Common VertexRoot CyclicReroot ComponentPruning ComponentPatch OrdinaryOffspring TerminalPort
open WP.V5.Brownian.BC.Geometry

abbrev ForestUnmarkedGeometry := Σ p : PatchShape, Coordinates p.shape × FiniteChildren p

def forestUnmarkedGeometry (d : FiniteForestSeed) : ForestUnmarkedGeometry :=
  ⟨d.1,d.2.1.1,d.2.2⟩

private theorem blackPatch_outgoingRed (p : PatchShape) (h : ¬ RootPortRed p) :
    ∃ r : Option (LeafNodeIndex p.shape), p.redLeaf = r.map Sum.inr := by
  cases hR : p.redLeaf with
  | none => exact ⟨none,rfl⟩
  | some i =>
    rcases i with ⟨⟩ | i
    · exact (h hR).elim
    · exact ⟨some i,rfl⟩

private theorem forestDownTree_patch_angles_black (d : FiniteForestSeed)
    (hBlack : ¬ RootPortRed d.1) (hp : BlobPatchCell d.1 d.2.1.1)
    (hc : ∀ p : BlackPort d.1, StrictAdmissible (Real.pi / 2) (d.2.2 p).1 (d.2.2 p).2) :
    let D := forestDownTree d
    candidateSeed (crop (decode D.1 D.2)) false = (⟨d.1,d.2.1.1⟩ : RootBlobSeed) := by
  obtain ⟨r,hr⟩ := blackPatch_outgoingRed d.1 hBlack
  have hCrop := forestDownTree_crop_black d r hr hp hc
  dsimp only at hCrop ⊢
  rw [hCrop]
  have h := congrArg (seedOfCropData false)
    (cropData_fillPatchLeaves d.1.shape d.2.1.1 r
      (fun i => decode (forestDownTrees d i).1 (forestDownTrees d i).2))
  refine h.trans ?_
  change (⟨⟨d.1.shape,r.map Sum.inr⟩,d.2.1.1⟩ : RootBlobSeed) = ⟨d.1,d.2.1.1⟩
  obtain ⟨⟨s,red⟩,⟨x,m⟩,c⟩ := d
  change red = r.map Sum.inr at hr
  change (⟨⟨s,r.map Sum.inr⟩,x⟩ : RootBlobSeed) = ⟨⟨s,red⟩,x⟩
  rw [← hr]

private theorem forestDownTree_blackChild_payload (d : FiniteForestSeed)
    (hBlack : ¬ RootPortRed d.1) (hp : BlobPatchCell d.1 d.2.1.1)
    (hc : ∀ p : BlackPort d.1, StrictAdmissible (Real.pi / 2) (d.2.2 p).1 (d.2.2 p).2)
    (j : LeafNodeIndex d.1.shape) (hj : d.1.redLeaf ≠ some (.inr j)) :
    let D := forestDownTree d
    blackPayloadAt (crop (decode D.1 D.2)) (nodeAddress d.1.shape (embedLeafNode d.1.shape j)) =
      some (decode (d.2.2 ⟨.inr j,hj⟩).1 (d.2.2 ⟨.inr j,hj⟩).2) := by
  obtain ⟨r,hr⟩ := blackPatch_outgoingRed d.1 hBlack
  have hCrop := forestDownTree_crop_black d r hr hp hc
  dsimp only at hCrop ⊢
  have hR : r ≠ some j := by
    intro h
    exact hj (hr.trans (congrArg (Option.map Sum.inr) h))
  rw [hCrop,blackPayloadAt_fillPatchLeaves _ _ r _ _ hR]
  change some (decode (forestSlotTree d (.inr j)).1 (forestSlotTree d (.inr j)).2) = _
  rw [forestSlotTree_black d (.inr j) hj]

/-- At the original black incoming orientation, both literal halves
determine all original discrete shapes, angular arrays and children. -/
theorem forestUnmarkedGeometry_eq_of_black_halves (d e : FiniteForestSeed)
    (hBlackD : ¬ RootPortRed d.1) (hBlackE : ¬ RootPortRed e.1)
    (hd : BlobPatchCell d.1 d.2.1.1) (he : BlobPatchCell e.1 e.2.1.1)
    (hDchild : ∀ p : BlackPort d.1, StrictAdmissible (Real.pi / 2) (d.2.2 p).1 (d.2.2 p).2)
    (hEchild : ∀ p : BlackPort e.1, StrictAdmissible (Real.pi / 2) (e.2.2 p).1 (e.2.2 p).2)
    (hDown : forestDownTree d = forestDownTree e) (hUp : forestUpTree d = forestUpTree e) :
    forestUnmarkedGeometry d = forestUnmarkedGeometry e := by
  have hdCandidate := forestDownTree_patch_angles_black d hBlackD hd hDchild
  have heCandidate := forestDownTree_patch_angles_black e hBlackE he hEchild
  dsimp only at hdCandidate heCandidate
  have hPatchAngle : (⟨d.1,d.2.1.1⟩ : RootBlobSeed) = ⟨e.1,e.2.1.1⟩ :=
    hdCandidate.symm.trans
      ((congrArg (fun D : FiniteTree => candidateSeed (crop (decode D.1 D.2)) false) hDown).trans
        heCandidate)
  obtain ⟨p,⟨x,m⟩,kids⟩ := d
  obtain ⟨p',⟨x',m'⟩,kids'⟩ := e
  have hPatch : p = p' := congrArg Sigma.fst hPatchAngle
  subst p'
  have hAngles : x = x' := eq_of_heq (Sigma.mk.inj hPatchAngle).2
  subst x'
  let d : FiniteForestSeed := ⟨p,⟨x,m⟩,kids⟩
  let e : FiniteForestSeed := ⟨p,⟨x,m'⟩,kids'⟩
  have hKids : kids = kids' := by
    funext j
    obtain ⟨j,hj⟩ := j
    cases j with
    | inl u =>
      cases u
      exact (forestSlotTree_black d (.inl ()) hj).symm.trans
        (hUp.trans (forestSlotTree_black e (.inl ()) hj))
    | inr j =>
      have hD := forestDownTree_blackChild_payload d hBlackD hd hDchild j hj
      have hE := forestDownTree_blackChild_payload e hBlackE he hEchild j hj
      dsimp only at hD hE
      have hPayload := congrArg (fun D : FiniteTree =>
        blackPayloadAt (crop (decode D.1 D.2)) (nodeAddress p.shape (embedLeafNode p.shape j))) hDown
      have hSame := Option.some.inj (hD.symm.trans (hPayload.trans hE))
      exact (pack_decode (kids ⟨.inr j,hj⟩).1 (kids ⟨.inr j,hj⟩).2).symm.trans
        ((congrArg packAngleTree hSame).trans (pack_decode (kids' ⟨.inr j,hj⟩).1
          (kids' ⟨.inr j,hj⟩).2))
  exact congrArg (fun a : FiniteChildren p => (⟨p,x,a⟩ : ForestUnmarkedGeometry)) hKids

end WP.V5.Brownian.BC.FiniteForestCoding
