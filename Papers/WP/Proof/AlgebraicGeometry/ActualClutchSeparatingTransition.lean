import Papers.WP.Proof.AlgebraicGeometry.ActualClutchSeparatingFrame

/-! Comparison units on both sides of a separating node agree in every family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Separating

open Contract
variable {S T U : Scheme.{0}} {g h m n : ℕ}
    {A : StableMarkedCurveFamily S g (m + 1)} {B : StableMarkedCurveFamily S h (n + 1)}
    {C : StableMarkedCurveFamily T g (m + 1)} {D : StableMarkedCurveFamily T h (n + 1)}

open ComplexEtale WP.Geometry.IntrinsicConormalMatching.Coherence
open WP.Geometry.SectionConormal.BaseChange

variable (J : Join A B) (K : Join C D) {f : S ⟶ T}
    (u : Cartesian f A C) (v : Cartesian f B D)
    [IsAffine S] [IsReduced S] [IsLocallyNoetherian S]
    [IsAffine T] [IsReduced T] [IsLocallyNoetherian T]

theorem Join.left_transport (t : Fin m) (r : unit T ≅ markedCotangent K.family (t.castAdd n)) :
    (J.map K u v).transport _ r ≪≫ J.leftIso t =
    u.transport t.castSucc (r ≪≫ K.leftIso t) := by
  apply Iso.ext
  rw [Iso.trans_hom,Cartesian.transport_hom,Cartesian.transport_hom,framePullback_post,
    Iso.trans_hom,Functor.mapIso_hom,Category.assoc,Category.assoc,J.left_natural]

theorem Join.right_transport (t : Fin n) (r : unit T ≅ markedCotangent K.family (t.natAdd m)) :
    (J.map K u v).transport _ r ≪≫ J.rightIso t =
    v.transport t.castSucc (r ≪≫ K.rightIso t) := by
  apply Iso.ext
  rw [Iso.trans_hom,Cartesian.transport_hom,Cartesian.transport_hom,framePullback_post,
    Iso.trans_hom,Functor.mapIso_hom,Category.assoc,Category.assoc,J.right_natural]

variable {E : StableMarkedCurveFamily U g (m + 1)} {F : StableMarkedCurveFamily U h (n + 1)}
    (L : Join E F) {q : S ⟶ U} (a : Cartesian q A E) (b : Cartesian q B F)
    [IsAffine U] [IsReduced U] [IsLocallyNoetherian U]

theorem Join.left_transition (t : Fin m)
    (r : unit T ≅ markedCotangent K.family (t.castAdd n))
    (s : unit U ≅ markedCotangent L.family (t.castAdd n)) :
    markedCotangentTransition ((J.map K u v).across (J.map L a b)) (t.castAdd n) r s =
      markedCotangentTransition (u.across a) t.castSucc (r ≪≫ K.leftIso t) (s ≪≫ L.leftIso t) := by
  rw [Cartesian.transition,Cartesian.transition,← J.left_transport K u v,
    ← J.left_transport L a b]
  apply congrArg unitIsoCoefficient
  apply Iso.ext
  simp only [Iso.trans_hom,Iso.symm_hom,Iso.trans_inv,Category.assoc (obj := S.Modules),
    Iso.hom_inv_id_assoc]

theorem Join.right_transition (t : Fin n)
    (r : unit T ≅ markedCotangent K.family (t.natAdd m))
    (s : unit U ≅ markedCotangent L.family (t.natAdd m)) :
    markedCotangentTransition ((J.map K u v).across (J.map L a b)) (t.natAdd m) r s =
      markedCotangentTransition (v.across b) t.castSucc
        (r ≪≫ K.rightIso t) (s ≪≫ L.rightIso t) := by
  rw [Cartesian.transition,Cartesian.transition,← J.right_transport K u v,
    ← J.right_transport L a b]
  apply congrArg unitIsoCoefficient
  apply Iso.ext
  simp only [Iso.trans_hom,Iso.symm_hom,Iso.trans_inv,Category.assoc (obj := S.Modules),
    Iso.hom_inv_id_assoc]

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Separating
