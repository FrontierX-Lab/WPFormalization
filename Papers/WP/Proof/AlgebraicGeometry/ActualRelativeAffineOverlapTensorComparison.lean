import Papers.WP.Proof.AlgebraicGeometry.ActualAffineCanonicalComparisonPullback
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineOverlapCompositeGround

/-! The actual smooth and nodal overlap comparison is the very same
comparison on the exact affine inverse-image tensor modules. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 1600
set_option maxHeartbeats 1400000

open AlgebraicGeometry CategoryTheory

namespace WP.AlgebraicGeometry.MarkedCurves.ActualRelativeCanonicalAffineChart

variable {R : Type} [CommRing R] {X : Scheme.{0}} {p : X ⟶ Spec (CommRingCat.of R)}
  {x y : X} {T : CommRingCat.{0}}
  (j : Spec T ⟶ X) (L : ActualRelativeCanonicalAffineChart p x)
  (k : Spec T ⟶ Spec L.ring) (hk : k ≫ L.toOriginal = j) [Etale k]

/-- The literal scheme inverse image, transported through the equal map
and the exact original ground-ring presentation. -/
def groundedPullbackTransport :
    letI := L.groundAlgebra
    letI := L.overlapAlgebra k
    (Scheme.Modules.pullback k).obj L.line ≅
      (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap L.ring T)))).obj L.groundedLine.sheaf := by
  letI := L.groundAlgebra
  letI := L.overlapAlgebra k
  apply eqToIso
  rw [L.overlapAlgebra_SpecMap k, L.groundedLine_sheaf]

omit [Etale k] in
/-- This transport is the literal pullback of the affine chart equality
together with the actual scheme-map equality. -/
theorem groundedPullbackTransport_eq :
    letI := L.groundAlgebra
    letI := L.overlapAlgebra k
    L.groundedPullbackTransport k =
      (Scheme.Modules.pullbackCongr (L.overlapAlgebra_SpecMap k).symm).app L.line ≪≫
        (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap L.ring T)))).mapIso
          (eqToIso L.groundedLine_sheaf.symm) := by
  let := L.groundAlgebra
  let := L.overlapAlgebra k
  let S := Spec.map (CommRingCat.ofHom (algebraMap L.ring T))
  let h := (L.overlapAlgebra_SpecMap k).symm
  let e := L.groundedLine_sheaf.symm
  have eqCast {Y Z : Scheme.{0}} {a b : Y ⟶ Z} (h : a = b)
      {P Q : Z.Modules} (e : P = Q) :
      (Scheme.Modules.pullbackCongr h).app P ≪≫ (Scheme.Modules.pullback b).mapIso (eqToIso e) =
        eqToIso (by rw [h, e]) := by
    subst b
    subst Q
    apply Iso.ext
    simp [Scheme.Modules.pullbackCongr]
  exact (eqCast h e).symm

variable (M : ActualRelativeCanonicalAffineChart p y) (m : Spec T ⟶ Spec M.ring)
  (hm : m ≫ M.toOriginal = j) [Etale m]

/-- On any actual affine overlap the original comparison agrees with
the tensor comparison over its literal common coefficient ring. -/
theorem lineCompareOn_eq_tensorComparison :
    letI := L.groundAlgebra
    letI := M.groundAlgebra
    letI := L.overlapAlgebra k
    letI := M.overlapAlgebra m
    letI := actualAffineMapAlgebra (j ≫ p)
    letI := L.overlapAlgebra_groundTower j k hk
    letI := M.overlapAlgebra_groundTower j m hm
    letI := L.overlapAlgebra_etale k
    letI := M.overlapAlgebra_etale m
    L.lineCompareOn j k hk M m hm =
      L.groundedPullbackTransport k ≪≫
        L.groundedLine.affineCanonicalComparison M.groundedLine
          (CommRingCat.ofHom (algebraMap L.ring T)) (CommRingCat.ofHom (algebraMap M.ring T)) rfl rfl ≪≫
        (M.groundedPullbackTransport m).symm := by
  let := L.groundAlgebra
  let := M.groundAlgebra
  let := L.overlapAlgebra k
  let := M.overlapAlgebra m
  let := actualAffineMapAlgebra (j ≫ p)
  let := L.overlapAlgebra_groundTower j k hk
  let := M.overlapAlgebra_groundTower j m hm
  let := L.overlapAlgebra_etale k
  let := M.overlapAlgebra_etale m
  rw [ActualRelativeAffineCanonicalLine.affineCanonicalComparison_eq_restriction]
  unfold lineCompareOn groundedLineOn_pullback
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Category.assoc]
  rfl

end WP.AlgebraicGeometry.MarkedCurves.ActualRelativeCanonicalAffineChart
