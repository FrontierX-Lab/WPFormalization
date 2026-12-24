import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestBlackDataInverse

/-! The actual red incoming charts recover their complete down-side
geometry, both for a singleton red vertex and a retained head patch. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteForestCoding

open Common VertexRoot CyclicReroot ComponentPruning ComponentPatch OrdinaryOffspring TerminalPort
open WP.V5.Brownian.BC.Geometry

theorem forestUpTree_eq_empty_of_red (d : FiniteForestSeed) (hr : RootPortRed d.1) :
    forestUpTree d = finiteEmptyTree := forestSlotTree_red d (.inl ()) hr

theorem fullForestTree_eq_down_of_red (d : FiniteForestSeed) (hr : RootPortRed d.1) :
    fullForestTree d = forestDownTree d := by
  change swingFiniteTree (forestUpTree d) (forestDownTree d) = _
  rw [forestUpTree_eq_empty_of_red d hr]
  rfl

private theorem forestDownTree_patch_angles_red_head (d : FiniteForestSeed)
    (hr : RootPortRed d.1) (hShape : d.1.shape ≠ .nil) (hp : BlobPatchCell d.1 d.2.1.1)
    (hc : ∀ p : BlackPort d.1, StrictAdmissible (Real.pi / 2) (d.2.2 p).1 (d.2.2 p).2) :
    let D := forestDownTree d
    candidateSeed (crop (decode D.1 D.2)) true = (⟨d.1,d.2.1.1⟩ : RootBlobSeed) := by
  have hCrop := forestDownTree_crop_red_head d hr hShape hp hc
  dsimp only at hCrop ⊢
  rw [hCrop]
  have h := congrArg (seedOfCropData true)
    (cropData_fillPatchLeaves d.1.shape d.2.1.1 none
      (fun i => decode (forestDownTrees d i).1 (forestDownTrees d i).2))
  refine h.trans ?_
  obtain ⟨⟨s,red⟩,⟨x,m⟩,c⟩ := d
  change red = some (.inl ()) at hr
  subst red
  rfl

private theorem forestDownTree_redHead_child_payload (d : FiniteForestSeed)
    (hr : RootPortRed d.1) (hShape : d.1.shape ≠ .nil) (hp : BlobPatchCell d.1 d.2.1.1)
    (hc : ∀ p : BlackPort d.1, StrictAdmissible (Real.pi / 2) (d.2.2 p).1 (d.2.2 p).2)
    (j : LeafNodeIndex d.1.shape) (hj : d.1.redLeaf ≠ some (.inr j)) :
    let D := forestDownTree d
    blackPayloadAt (crop (decode D.1 D.2)) (nodeAddress d.1.shape (embedLeafNode d.1.shape j)) =
      some (decode (d.2.2 ⟨.inr j,hj⟩).1 (d.2.2 ⟨.inr j,hj⟩).2) := by
  have hCrop := forestDownTree_crop_red_head d hr hShape hp hc
  dsimp only at hCrop ⊢
  rw [hCrop,blackPayloadAt_fillPatchLeaves _ _ none _ _ (by simp)]
  change some (decode (forestSlotTree d (.inr j)).1 (forestSlotTree d (.inr j)).2) = _
  rw [forestSlotTree_black d (.inr j) hj]

/-- With a retained incoming red leaf, the genuine nontrivial down-side
patch and all of its complete black children are decoded from its tree. -/
theorem forestUnmarkedGeometry_eq_of_red_head (d e : FiniteForestSeed)
    (hrd : RootPortRed d.1) (hre : RootPortRed e.1)
    (hShapeD : d.1.shape ≠ .nil) (hShapeE : e.1.shape ≠ .nil)
    (hd : BlobPatchCell d.1 d.2.1.1) (he : BlobPatchCell e.1 e.2.1.1)
    (hDchild : ∀ p : BlackPort d.1, StrictAdmissible (Real.pi / 2) (d.2.2 p).1 (d.2.2 p).2)
    (hEchild : ∀ p : BlackPort e.1, StrictAdmissible (Real.pi / 2) (e.2.2 p).1 (e.2.2 p).2)
    (hDown : forestDownTree d = forestDownTree e) :
    forestUnmarkedGeometry d = forestUnmarkedGeometry e := by
  have hdCandidate := forestDownTree_patch_angles_red_head d hrd hShapeD hd hDchild
  have heCandidate := forestDownTree_patch_angles_red_head e hre hShapeE he hEchild
  dsimp only at hdCandidate heCandidate
  have hPatchAngle : (⟨d.1,d.2.1.1⟩ : RootBlobSeed) = ⟨e.1,e.2.1.1⟩ :=
    hdCandidate.symm.trans
      ((congrArg (fun D : FiniteTree => candidateSeed (crop (decode D.1 D.2)) true) hDown).trans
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
    | inl u => cases u; exact (hj hrd).elim
    | inr j =>
      have hD := forestDownTree_redHead_child_payload d hrd hShapeD hd hDchild j hj
      have hE := forestDownTree_redHead_child_payload e hre hShapeE he hEchild j hj
      dsimp only at hD hE
      have hPayload := congrArg (fun D : FiniteTree => blackPayloadAt (crop (decode D.1 D.2))
        (nodeAddress p.shape (embedLeafNode p.shape j))) hDown
      have hSame := Option.some.inj (hD.symm.trans (hPayload.trans hE))
      exact (pack_decode (kids ⟨.inr j,hj⟩).1 (kids ⟨.inr j,hj⟩).2).symm.trans
        ((congrArg packAngleTree hSame).trans (pack_decode (kids' ⟨.inr j,hj⟩).1
          (kids' ⟨.inr j,hj⟩).2))
  exact congrArg (fun a : FiniteChildren p => (⟨p,x,a⟩ : ForestUnmarkedGeometry)) hKids

/-- For the singleton red incoming patch, the only complete child is
the entire original down-side tree. -/
theorem forestUnmarkedGeometry_eq_of_red_singleton (d e : FiniteForestSeed)
    (hrd : RootPortRed d.1) (hre : RootPortRed e.1)
    (hsd : d.1.shape = .nil) (hse : e.1.shape = .nil)
    (hDown : forestDownTree d = forestDownTree e) :
    forestUnmarkedGeometry d = forestUnmarkedGeometry e := by
  obtain ⟨⟨s,r⟩,⟨x,m⟩,kids⟩ := d
  obtain ⟨⟨s',r'⟩,⟨x',m'⟩,kids'⟩ := e
  change s = .nil at hsd
  change s' = .nil at hse
  subst s s'
  change r = some (.inl ()) at hrd
  change r' = some (.inl ()) at hre
  subst r r'
  have hAngles : x = x' := by
    funext i
    exact Fin.elim0 i
  subst x'
  let p : PatchShape := ⟨.nil,some (.inl ())⟩
  let d : FiniteForestSeed := ⟨p,⟨x,m⟩,kids⟩
  let e : FiniteForestSeed := ⟨p,⟨x,m'⟩,kids'⟩
  have hD : forestDownTree d = forestSlotTree d (.inr ()) := rfl
  have hE : forestDownTree e = forestSlotTree e (.inr ()) := rfl
  have hKids : kids = kids' := by
    funext j
    obtain ⟨j,hj⟩ := j
    cases j with
    | inl u => cases u; exact (hj rfl).elim
    | inr u =>
      cases u
      exact (forestSlotTree_black d (.inr ()) hj).symm.trans
        (hD.symm.trans (hDown.trans (hE.trans (forestSlotTree_black e (.inr ()) hj))))
  exact congrArg (fun a : FiniteChildren p => (⟨p,x,a⟩ : ForestUnmarkedGeometry)) hKids

end WP.V5.Brownian.BC.FiniteForestCoding
