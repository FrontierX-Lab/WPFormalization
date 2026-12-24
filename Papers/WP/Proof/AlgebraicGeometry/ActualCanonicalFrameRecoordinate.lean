import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeCanonicalModuleTransition
import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalTransportedFrameUnit

/-! Invariance of the normalized actual frame under isomorphic affine
coordinates of the same original open. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

namespace WP.AlgebraicGeometry.MarkedCurves.ActualRelativeCanonicalModuleFrame

open ActualRelativeAffineCanonicalLine

variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
  {X : Scheme.{0}} {p : X ⟶ Spec (CommRingCat.of R)} {x : X}
  (F : ActualRelativeCanonicalModuleFrame p x)
  (e : letI := F.ground; F.ring ≃ₐ[R] B)

/-- The contravariant affine map of the original coordinate isomorphism. -/
def coordinateMap : Spec (CommRingCat.of B) ⟶ Spec F.ring :=
  letI := F.ground
  Spec.map e.toCommRingCatIso.hom

private instance coordinateMap_isIso : IsIso (F.coordinateMap e) := by
  let := F.ground
  change IsIso (Spec.map e.toCommRingCatIso.hom)
  infer_instance

variable (k : Spec (CommRingCat.of B) ⟶ X) (hk : k = F.coordinateMap e ≫ F.toOriginal)

/-- Write the genuine original frame in isomorphic affine chart
coordinates, with its normalized affine restriction comparison. -/
def recoordinate : ActualRelativeCanonicalModuleFrame p x := by
  let := F.ground
  let : Algebra F.ring B := e.toRingHom.toAlgebra
  let : IsScalarTower R F.ring B := IsScalarTower.of_algebraMap_eq (fun r => (e.commutes r).symm)
  let : Algebra.Etale F.ring B := RingHom.etale_algebraMap.mp
    (RingHom.Etale.of_bijective e.bijective)
  refine {
    ring := CommRingCat.of B
    ground := inferInstance
    toOriginal := k
    openImmersion := hk.symm ▸ inferInstance
    point := ?_
    projection_eq := ?_
    line := F.line.affineRestriction
    frame := extensionFrame F.frame ≪≫ₗ F.line.affineRestrictionIso.val }
  · obtain ⟨z, hz⟩ := F.point
    refine ⟨inv (F.coordinateMap e) z, ?_⟩
    rw [hk, ← Scheme.Hom.comp_apply, IsIso.inv_hom_id_assoc]
    exact hz
  · rw [hk, Category.assoc, F.projection_eq]
    unfold coordinateMap
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    ext r
    exact e.commutes r

set_option maxHeartbeats 450000 in
-- Pull back the unit coefficient on the new affine chart to its actual overlap ring.
/-- Changing to isomorphic coordinates sends the actual normalized frame to
the original frame with coefficient one on every actual affine subopen. -/
theorem recoordinate_transition_one {W : X.Opens} (hW : IsAffineOpen W)
    (i : W ≤ F.originalOpen) (j : W ≤ (F.recoordinate e k hk).originalOpen) :
    F.transition (F.recoordinate e k hk) hW i j = 1 := by
  let G := F.recoordinate e k hk
  let a := F.coordinateMap e
  let U := Γ(X, W)
  have ha : G.fromAffineOpen hW j ≫ a = F.fromAffineOpen hW i := by
    apply (cancel_mono F.toOriginal).mp
    rw [Category.assoc, ← hk, ← show G.toOriginal = k from rfl,
      G.fromAffineOpen_comp, F.fromAffineOpen_comp]
  let := F.ground
  let := G.ground
  let : Algebra F.ring B := e.toRingHom.toAlgebra
  let : Algebra.Etale F.ring B := RingHom.etale_algebraMap.mp
    (RingHom.Etale.of_bijective e.bijective)
  let : Algebra R U := actualAffineMapAlgebra (hW.fromSpec ≫ p)
  let : Algebra F.ring U := actualAffineMapAlgebra (F.fromAffineOpen hW i)
  let : Algebra B U := actualAffineMapAlgebra (G.fromAffineOpen hW j)
  let : IsScalarTower R F.ring B := IsScalarTower.of_algebraMap_eq (fun r => (e.commutes r).symm)
  let : IsScalarTower R F.ring U := F.overlapGroundTower hW i
  let : IsScalarTower R B U := G.overlapGroundTower hW j
  let : Algebra.Etale F.ring U := actualAffineMapAlgebra_etale (F.fromAffineOpen hW i)
  let : Algebra.Etale B U := actualAffineMapAlgebra_etale (G.fromAffineOpen hW j)
  let : IsScalarTower F.ring B U := by
    have h := actualAffineMapAlgebra_compTower a (G.fromAffineOpen hW j)
    have hAlg : actualAffineMapAlgebra a = e.toRingHom.toAlgebra := by
      unfold a coordinateMap actualAffineMapAlgebra
      rw [Spec.preimage_map]
      rfl
    rw [ha, hAlg] at h
    exact h
  apply Units.ext
  change (F.line.extensionTransition (B := B) (T := U) G.line F.frame G.frame : U) = 1
  rw [← F.line.extensionTransition_restrict (B := B) (T := B) G.line F.frame G.frame]
  have h := congrArg Units.val
    (F.line.extensionTransition_affineRestriction_one (B := B) F.frame)
  change (F.line.extensionTransition (B := B) (T := B) G.line F.frame G.frame : B) = 1 at h
  rw [h, map_one]

end WP.AlgebraicGeometry.MarkedCurves.ActualRelativeCanonicalModuleFrame
