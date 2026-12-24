import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalAtlasAffineOverlapAssembly
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineOverlapCompositeGround

/-! The exact relative canonical line is invariant under an original
isomorphism of total schemes over its affine relative ground. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.ActualRelativeCanonicalModuleFrame

variable {R : Type} [CommRing R] {X Y : Scheme.{0}}
  {p : X ⟶ Spec (CommRingCat.of R)} {q : Y ⟶ Spec (CommRingCat.of R)}
  (e : Y ≅ X) (he : e.hom ≫ p = q)
  {y z : Y} (F : ActualRelativeCanonicalModuleFrame p (e.hom y))
  (G : ActualRelativeCanonicalModuleFrame p (e.hom z))

/-- Transport an original affine canonical frame by the actual family
isomorphism, preserving its coefficient ring and frame vector. -/
def transportIso : ActualRelativeCanonicalModuleFrame q y := by
  refine
    { ring := F.ring
      ground := F.ground
      toOriginal := F.toOriginal ≫ e.inv
      openImmersion := inferInstance
      point := ?_
      projection_eq := ?_
      line := F.line
      frame := F.frame }
  · obtain ⟨a, ha⟩ := F.point
    refine ⟨a, ?_⟩
    rw [Scheme.Hom.comp_apply, ha, ← Scheme.Hom.comp_apply, Iso.hom_inv_id]
    rfl
  · rw [Category.assoc, ← he, Iso.inv_hom_id_assoc, F.projection_eq]

/-- The transported original affine chart is exactly the inverse image
of the original open under the given family isomorphism. -/
theorem transportIso_originalOpen :
    (transportIso e he F).originalOpen = e.hom ⁻¹ᵁ F.originalOpen := by
  change (F.toOriginal ≫ e.inv).opensRange = e.hom ⁻¹ᵁ F.toOriginal.opensRange
  rw [Scheme.Hom.opensRange_comp, Scheme.Hom.inv_image]

variable {W : X.Opens} (hW : IsAffineOpen W) (hV : IsAffineOpen (e.hom ⁻¹ᵁ W))
  (i : W ≤ F.originalOpen) (j : W ≤ G.originalOpen)
  (i' : e.hom ⁻¹ᵁ W ≤ (F.transportIso e he).originalOpen)
  (j' : e.hom ⁻¹ᵁ W ≤ (G.transportIso e he).originalOpen)

private abbrev transportedOpenMap := Spec.map (e.hom.app W)

private theorem transportedOpenMap_fromSpec :
    transportedOpenMap (W := W) e ≫ hW.fromSpec = hV.fromSpec ≫ e.hom := by
  have h := hW.SpecMap_appLE_fromSpec e.hom hV le_rfl
  rw [e.hom.appLE_eq_app] at h
  exact h

private theorem transportIso_fromAffineOpen :
    (F.transportIso e he).fromAffineOpen hV i' =
      transportedOpenMap (W := W) e ≫ F.fromAffineOpen hW i := by
  let F' := F.transportIso e he
  let a := F'.fromAffineOpen hV i'
  have h : a ≫ F.toOriginal ≫ e.inv = hV.fromSpec := F'.fromAffineOpen_comp hV i'
  have h' := congrArg (fun k => k ≫ e.hom) h
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h'
  apply (cancel_mono F.toOriginal).mp
  rw [Category.assoc, F.fromAffineOpen_comp, transportedOpenMap_fromSpec e hW hV]
  exact h'

set_option maxHeartbeats 500000 in
-- The etale scalar action types use the actual affine-open rings on both schemes.
/-- Pulling back the actual original overlap section gives the section
of the two transported original frames. -/
theorem transportIso_transition :
    e.hom.app W (F.transition G hW i j : Γ(X, W)) =
      ((F.transportIso e he).transition (G.transportIso e he) hV i' j' : Γ(Y, e.hom ⁻¹ᵁ W)) := by
  let a := transportedOpenMap (W := W) e
  let F' := F.transportIso e he
  let G' := G.transportIso e he
  let A := F.ring
  let B := G.ring
  let T := Γ(X, W)
  let U := Γ(Y, e.hom ⁻¹ᵁ W)
  let : IsIso (e.hom.app W) := e.hom.isIso_app W
    (by rw [Scheme.Hom.opensRange_of_isIso]; exact le_top)
  let : IsOpenImmersion a := by
    change IsOpenImmersion (Spec.map (e.hom.app W))
    infer_instance
  let := F.ground
  let := G.ground
  let : Algebra R T := actualAffineMapAlgebra (hW.fromSpec ≫ p)
  let : Algebra R U := actualAffineMapAlgebra (hV.fromSpec ≫ q)
  let : Algebra T U := actualAffineMapAlgebra a
  let : Algebra A T := actualAffineMapAlgebra (F.fromAffineOpen hW i)
  let : Algebra B T := actualAffineMapAlgebra (G.fromAffineOpen hW j)
  let : Algebra A U := actualAffineMapAlgebra (F'.fromAffineOpen hV i')
  let : Algebra B U := actualAffineMapAlgebra (G'.fromAffineOpen hV j')
  let : IsScalarTower R A T := F.overlapGroundTower hW i
  let : IsScalarTower R B T := G.overlapGroundTower hW j
  let : IsScalarTower R A U := F'.overlapGroundTower hV i'
  let : IsScalarTower R B U := G'.overlapGroundTower hV j'
  let : IsScalarTower A T U := by
    have h := actualAffineMapAlgebra_compTower (F.fromAffineOpen hW i) a
    rw [← transportIso_fromAffineOpen e he F hW hV i i'] at h
    exact h
  let : IsScalarTower B T U := by
    have h := actualAffineMapAlgebra_compTower (G.fromAffineOpen hW j) a
    rw [← transportIso_fromAffineOpen e he G hW hV j j'] at h
    exact h
  let : IsScalarTower R T U := by
    have h : a ≫ (hW.fromSpec ≫ p) = hV.fromSpec ≫ q := by
      rw [← Category.assoc, transportedOpenMap_fromSpec e hW hV, Category.assoc, he]
    have h' := actualAffineMapAlgebra_compTower (hW.fromSpec ≫ p) a
    rw [h] at h'
    exact h'
  let : Algebra.Etale A T := F.overlapEtale hW i
  let : Algebra.Etale B T := G.overlapEtale hW j
  let : Algebra.Etale A U := F'.overlapEtale hV i'
  let : Algebra.Etale B U := G'.overlapEtale hV j'
  let : Algebra.Etale T U := actualAffineMapAlgebra_etale a
  have hmap : algebraMap T U = (e.hom.app W).hom := by
    change (Spec.preimage (Spec.map (e.hom.app W))).hom = _
    rw [Spec.preimage_map]
  change (e.hom.app W).hom (F.transition G hW i j : T) =
    (F'.transition G' hV i' j' : U)
  rw [← hmap]
  exact F.line.extensionTransition_restrict G.line F.frame G.frame

/-- Transport by the original identity leaves the actual affine frame unchanged. -/
theorem transportIso_id {x : X} (F : ActualRelativeCanonicalModuleFrame p x) :
    F.transportIso (Iso.refl X) (by simp) = F := by
  cases F
  simp only [transportIso, Iso.refl_inv, Category.comp_id]

/-- Successive relative scheme isomorphisms transport the same actual
affine frame as their composite. -/
theorem transportIso_comp {Z : Scheme.{0}} {r : Z ⟶ Spec (CommRingCat.of R)}
    (d : Z ≅ Y) (hd : d.hom ≫ q = r) {x : Z}
    (F : ActualRelativeCanonicalModuleFrame p (e.hom (d.hom x))) :
    (F.transportIso e he).transportIso d hd =
      F.transportIso (d ≪≫ e) (by rw [Iso.trans_hom, Category.assoc, he, hd]) := by
  cases F
  simp only [transportIso, Iso.trans_inv, Category.assoc]

/-- The actual affine restriction maps commute with the transported chart
and the original relative isomorphism. -/
theorem transportIso_fromAffineOpen_eq :
    (F.transportIso e he).fromAffineOpen hV i' =
      Spec.map (e.hom.app W) ≫ F.fromAffineOpen hW i :=
  transportIso_fromAffineOpen e he F hW hV i i'

end WP.AlgebraicGeometry.MarkedCurves.ActualRelativeCanonicalModuleFrame

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] {X Y : Scheme.{0}} [X.IsSeparated] [Y.IsSeparated]
  {p : X ⟶ Spec (CommRingCat.of R)} {q : Y ⟶ Spec (CommRingCat.of R)}
  (e : Y ≅ X) (he : e.hom ≫ p = q)
  (F : ∀ x : X, ActualRelativeCanonicalModuleFrame p x)
  (G : ∀ y : Y, ActualRelativeCanonicalModuleFrame q y)

/-- An actual isomorphism of relative curves identifies their canonical
lines, for any two genuine affine frame atlases. -/
def actualCanonicalModuleAtlasLine_familyIso :
    (Scheme.Modules.pullback e.hom).obj (actualCanonicalModuleAtlasLine F) ≅
      actualCanonicalModuleAtlasLine G := by
  let H (y : Y) := (F (e.hom y)).transportIso e he
  have hOpen (y : Y) : e.hom ⁻¹ᵁ (F (e.hom y)).originalOpen = (H y).originalOpen :=
    ((F (e.hom y)).transportIso_originalOpen e he).symm
  refine actualCanonicalModuleAtlasLine_pullback_of_affineOverlapTransitions e.hom F H hOpen ?_ ≪≫
    actualCanonicalModuleAtlasLine_choiceIso H G
  intro y z hV
  let hW := (F (e.hom y)).originalOpen_isAffine.inf (F (e.hom z)).originalOpen_isAffine
  exact (F (e.hom z)).transportIso_transition e he (F (e.hom y)) hW hV
    inf_le_right inf_le_left _ _

/-- Changing the target frame atlas commutes with transport along the
original relative scheme isomorphism. -/
theorem actualCanonicalModuleAtlasLine_familyIso_targetChoice
    (H : ∀ y : Y, ActualRelativeCanonicalModuleFrame q y) :
    actualCanonicalModuleAtlasLine_familyIso e he F G ≪≫
      actualCanonicalModuleAtlasLine_choiceIso G H =
      actualCanonicalModuleAtlasLine_familyIso e he F H := by
  unfold actualCanonicalModuleAtlasLine_familyIso
  rw [Iso.trans_assoc, actualCanonicalModuleAtlasLine_choiceIso_trans]

end WP.AlgebraicGeometry.MarkedCurves
