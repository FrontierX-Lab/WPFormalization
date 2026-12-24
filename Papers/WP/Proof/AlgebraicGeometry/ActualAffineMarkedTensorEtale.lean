import Papers.WP.Proof.AlgebraicGeometry.ActualAffineMarkedTensorPullback
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-! Actual tensor square preserves the étale original base chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

/-- Étale change of the original base makes the literal tensor inclusion of
the actual original affine curve étale. -/
theorem actualAffineMarkedTensorPullback_etale
    {R A B : Type} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [Algebra.Etale R B] :
    (Algebra.TensorProduct.includeRight (R := R) (A := B) (B := A)).toRingHom.Etale := by
  let p := Spec.map (CommRingCat.ofHom (algebraMap R A))
  let v := Spec.map (CommRingCat.ofHom (algebraMap R B))
  let d := actualAffineMarkedTensorPullbackIso (R := R) (A := A) (B := B)
  let j := Spec.map (CommRingCat.ofHom
    (Algebra.TensorProduct.includeRight (R := R) (A := B) (B := A)).toRingHom)
  let : Etale v := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)
  have hComp : Etale (d.hom ≫ j) := by
    rw [actualAffineMarkedTensorPullbackIso_fst]
    exact inferInstanceAs (Etale (pullback.fst p v))
  have h : Etale j := (MorphismProperty.cancel_left_of_respectsIso (@Etale) d.hom j).mp hComp
  exact (HasRingHomProperty.Spec_iff (P := @Etale)).mp h

end WP.AlgebraicGeometry.MarkedCurves
