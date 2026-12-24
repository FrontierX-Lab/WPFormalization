import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalAtlasSchemeIso

/-! The actual affine canonical comparisons restrict along a genuine open
immersion over the original affine ground. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.ActualRelativeCanonicalModuleFrame

variable {R : Type} [CommRing R] {X Y : Scheme.{0}}
  {p : X ⟶ Spec (CommRingCat.of R)} {q : Y ⟶ Spec (CommRingCat.of R)}
  (f : Y ⟶ X) [IsOpenImmersion f] (hf : f ≫ p = q)
  {y z : Y} (F : ActualRelativeCanonicalModuleFrame q y)
  (G : ActualRelativeCanonicalModuleFrame q z)

/-- View the actual affine frame of an open subscheme in the original scheme. -/
def pushOpen : ActualRelativeCanonicalModuleFrame p (f y) := by
  refine
    { ring := F.ring
      ground := F.ground
      toOriginal := F.toOriginal ≫ f
      openImmersion := inferInstance
      point := ?_
      projection_eq := ?_
      line := F.line
      frame := F.frame }
  · obtain ⟨a, ha⟩ := F.point
    exact ⟨a, congrArg f ha⟩
  · rw [Category.assoc, hf, F.projection_eq]

/-- The pushed chart restricts to precisely the original affine open. -/
theorem pushOpen_originalOpen :
    f ⁻¹ᵁ (F.pushOpen f hf).originalOpen = F.originalOpen := by
  change f ⁻¹ᵁ (F.toOriginal ≫ f).opensRange = F.toOriginal.opensRange
  rw [Scheme.Hom.opensRange_comp, f.preimage_image_eq]

variable {W : X.Opens} (hW : IsAffineOpen W) (hV : IsAffineOpen (f ⁻¹ᵁ W))
  (i : W ≤ (F.pushOpen f hf).originalOpen) (j : W ≤ (G.pushOpen f hf).originalOpen)
  (i' : f ⁻¹ᵁ W ≤ F.originalOpen) (j' : f ⁻¹ᵁ W ≤ G.originalOpen)

private abbrev openMap := Spec.map (f.app W)

omit [IsOpenImmersion f] in
private theorem openMap_fromSpec :
    openMap (W := W) f ≫ hW.fromSpec = hV.fromSpec ≫ f := by
  have h := hW.SpecMap_appLE_fromSpec f hV le_rfl
  rw [f.appLE_eq_app] at h
  exact h

private theorem pushOpen_fromAffineOpen :
    F.fromAffineOpen hV i' =
      openMap (W := W) f ≫ (F.pushOpen f hf).fromAffineOpen hW i := by
  apply (cancel_mono (F.toOriginal ≫ f)).mp
  change F.fromAffineOpen hV i' ≫ F.toOriginal ≫ f =
    (openMap (W := W) f ≫ (F.pushOpen f hf).fromAffineOpen hW i) ≫
      (F.pushOpen f hf).toOriginal
  rw [← Category.assoc, F.fromAffineOpen_comp, Category.assoc,
    (F.pushOpen f hf).fromAffineOpen_comp, openMap_fromSpec f hW hV]

set_option maxHeartbeats 650000 in
-- Compare the genuine affine-overlap structure homomorphism with the two original coefficient modules.
/-- The actual original canonical overlap section restricts to the
section calculated directly using the chart of the open subscheme. -/
theorem pushOpen_transition (hle : W ≤ f.opensRange) :
    f.app W ((F.pushOpen f hf).transition (G.pushOpen f hf) hW i j : Γ(X, W)) =
      (F.transition G hV i' j' : Γ(Y, f ⁻¹ᵁ W)) := by
  let a := openMap (W := W) f
  let F' := F.pushOpen f hf
  let G' := G.pushOpen f hf
  let A := F.ring
  let B := G.ring
  let T := Γ(X, W)
  let U := Γ(Y, f ⁻¹ᵁ W)
  let : IsIso (f.app W) := f.isIso_app W hle
  let : IsOpenImmersion a := by
    change IsOpenImmersion (Spec.map (f.app W))
    infer_instance
  let := F.ground
  let := G.ground
  let : Algebra R T := actualAffineMapAlgebra (hW.fromSpec ≫ p)
  let : Algebra R U := actualAffineMapAlgebra (hV.fromSpec ≫ q)
  let : Algebra T U := actualAffineMapAlgebra a
  let : Algebra A T := actualAffineMapAlgebra (F'.fromAffineOpen hW i)
  let : Algebra B T := actualAffineMapAlgebra (G'.fromAffineOpen hW j)
  let : Algebra A U := actualAffineMapAlgebra (F.fromAffineOpen hV i')
  let : Algebra B U := actualAffineMapAlgebra (G.fromAffineOpen hV j')
  let : IsScalarTower R A T := F'.overlapGroundTower hW i
  let : IsScalarTower R B T := G'.overlapGroundTower hW j
  let : IsScalarTower R A U := F.overlapGroundTower hV i'
  let : IsScalarTower R B U := G.overlapGroundTower hV j'
  let : IsScalarTower A T U := by
    have h := actualAffineMapAlgebra_compTower (F'.fromAffineOpen hW i) a
    rw [← pushOpen_fromAffineOpen f hf F hW hV i i'] at h
    exact h
  let : IsScalarTower B T U := by
    have h := actualAffineMapAlgebra_compTower (G'.fromAffineOpen hW j) a
    rw [← pushOpen_fromAffineOpen f hf G hW hV j j'] at h
    exact h
  let : IsScalarTower R T U := by
    have h : a ≫ (hW.fromSpec ≫ p) = hV.fromSpec ≫ q := by
      rw [← Category.assoc, openMap_fromSpec f hW hV, Category.assoc, hf]
    have h' := actualAffineMapAlgebra_compTower (hW.fromSpec ≫ p) a
    rw [h] at h'
    exact h'
  let : Algebra.Etale A T := F'.overlapEtale hW i
  let : Algebra.Etale B T := G'.overlapEtale hW j
  let : Algebra.Etale A U := F.overlapEtale hV i'
  let : Algebra.Etale B U := G.overlapEtale hV j'
  let : Algebra.Etale T U := actualAffineMapAlgebra_etale a
  have hmap : algebraMap T U = (f.app W).hom := by
    change (Spec.preimage (Spec.map (f.app W))).hom = _
    rw [Spec.preimage_map]
  change (f.app W).hom (F'.transition G' hW i j : T) = (F.transition G hV i' j' : U)
  rw [← hmap]
  exact F.line.extensionTransition_restrict G.line F.frame G.frame

end WP.AlgebraicGeometry.MarkedCurves.ActualRelativeCanonicalModuleFrame
