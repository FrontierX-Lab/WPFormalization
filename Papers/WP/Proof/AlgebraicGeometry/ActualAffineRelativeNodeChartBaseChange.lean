import Papers.WP.Proof.AlgebraicGeometry.ActualAffineRelativeNodeChartMaps
import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeCoefficientBaseChange

/-! Affine change of the actual two étale maps of an original relative
node chart along an arbitrary map of the original ground. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits TensorProduct

namespace WP.AlgebraicGeometry.UniversalSmoothing

private theorem etale_after_pushout {X Y Z T : CommRingCat.{0}} {f : X ⟶ Y} {g : X ⟶ Z}
    {i : Y ⟶ T} {j : Z ⟶ T} (p : IsPushout f g i j) (hf : f.hom.Etale) : j.hom.Etale := by
  have h := (RingHom.isStableUnderCobaseChange_toMorphismProperty_iff
    (P := @RingHom.Etale)).mpr RingHom.Etale.isStableUnderBaseChange
  exact h.1 p.flip hf

namespace ActualAffineRelativeNodeChartMaps

variable {R C B S : Type} [CommRing R] [CommRing C] [CommRing B] [CommRing S]
  [Algebra R B] [Algebra R S] (L : ActualAffineRelativeNodeChartMaps R C B)

private abbrev oldA := NodeTensor.CoordinateRing C L.smoothing

private abbrev C' := by
  letI : Algebra R C := L.coefficient.toAlgebra
  exact S ⊗[R] C

private noncomputable instance changedCoefficientRing : CommRing (C' (S := S) L) := by
  letI : Algebra R C := L.coefficient.toAlgebra
  exact inferInstanceAs (CommRing (S ⊗[R] C))

private noncomputable instance changedCoefficientAlgebra : Algebra S (C' (S := S) L) := by
  letI : Algebra R C := L.coefficient.toAlgebra
  exact inferInstanceAs (Algebra S (S ⊗[R] C))

private abbrev changeC : C →+* C' (S := S) L := by
  letI : Algebra R C := L.coefficient.toAlgebra
  exact Algebra.TensorProduct.includeRight.toRingHom

private abbrev newA := NodeTensor.CoordinateRing (C' (S := S) L) (changeC (S := S) L L.smoothing)

private abbrev baseStep := CommRingCat.ofHom (algebraMap R S)
private abbrev baseC := CommRingCat.ofHom (algebraMap S (C' (S := S) L))
private abbrev oldBaseA := CommRingCat.ofHom L.coefficient ≫
  CommRingCat.ofHom (NodeTensor.coefficientHom L.smoothing)
private abbrev newBaseA := baseC (S := S) L ≫
  CommRingCat.ofHom (NodeTensor.coefficientHom (changeC (S := S) L L.smoothing))
private abbrev changeA :=
  CommRingCat.ofHom (NodeTensor.coefficientChange (changeC (S := S) L) L.smoothing)
private abbrev changeB :=
  CommRingCat.ofHom (R := B) (S := S ⊗[R] B) Algebra.TensorProduct.includeRight.toRingHom
private abbrev baseB := CommRingCat.ofHom (algebraMap S (S ⊗[R] B))

private theorem coefficientPushout :
    IsPushout (CommRingCat.ofHom L.coefficient) (baseStep (R := R) (S := S))
      (CommRingCat.ofHom (changeC (S := S) L)) (baseC (S := S) L) := by
  let : Algebra R C := L.coefficient.toAlgebra
  exact (CommRingCat.isPushout_tensorProduct R S C).flip

private theorem originalCoordinateGround :
    oldBaseA L ≫ CommRingCat.ofHom L.coordinate = CommRingCat.ofHom (algebraMap R B) := by
  apply CommRingCat.hom_ext
  change L.coordinate.comp ((NodeTensor.coefficientHom L.smoothing).comp L.coefficient) = _
  rw [NodeTensor.coefficientHom_eq_algebraMap, ← RingHom.comp_assoc]
  exact L.ground_eq

private theorem changedNodeGroundPushout :
    IsPushout (oldBaseA L) (baseStep (R := R) (S := S))
      (changeA (S := S) L) (newBaseA (S := S) L) :=
  (coefficientPushout (S := S) L).paste_horiz
    (NodeTensor.coefficientChange_isPushout (changeC (S := S) L) L.smoothing)

private theorem changedFullGroundPushout :
    IsPushout (oldBaseA L ≫ CommRingCat.ofHom L.coordinate)
      (baseStep (R := R) (S := S)) (changeB (R := R) (B := B) (S := S))
      (baseB (R := R) (B := B) (S := S)) := by
  rw [originalCoordinateGround L]
  exact (CommRingCat.isPushout_tensorProduct R S B).flip

/-- The changed node's literal coordinate map is induced by the two
original coefficient and coordinate maps into the scalar-extended chart. -/
def baseChangeCoordinate :
    CommRingCat.of (newA (S := S) L) ⟶ CommRingCat.of (S ⊗[R] B) :=
  (changedNodeGroundPushout (S := S) L).desc
    (CommRingCat.ofHom L.coordinate ≫ changeB (R := R) (S := S))
    (baseB (R := R) (B := B) (S := S))
    (by rw [← Category.assoc, (changedFullGroundPushout (S := S) L).w])

/-- The actual changed coordinate is étale by the actual pushout
against the old node, with no flatness assumption on the new ground. -/
theorem baseChangeCoordinate_isPushout :
    IsPushout (CommRingCat.ofHom L.coordinate) (changeA (S := S) L)
      (changeB (R := R) (B := B) (S := S)) (baseChangeCoordinate (S := S) L) :=
  (changedFullGroundPushout (S := S) L).of_left' (changedNodeGroundPushout (S := S) L)

/-- The original affine relative node chart after arbitrary scalar extension. -/
def baseChange (S : Type) [CommRing S] [Algebra R S] :
    ActualAffineRelativeNodeChartMaps S (C' (S := S) L) (S ⊗[R] B) where
  smoothing := changeC (S := S) L L.smoothing
  coefficient := (baseC (S := S) L).hom
  coordinate := (baseChangeCoordinate (S := S) L).hom
  coefficient_etale := etale_after_pushout (coefficientPushout (S := S) L) L.coefficient_etale
  coordinate_etale :=
    etale_after_pushout (baseChangeCoordinate_isPushout (S := S) L) L.coordinate_etale
  ground_eq := by
    have h := (changedNodeGroundPushout (S := S) L).inr_desc
      (CommRingCat.ofHom L.coordinate ≫ changeB (R := R) (S := S))
      (baseB (R := R) (B := B) (S := S))
      (by rw [← Category.assoc, (changedFullGroundPushout (S := S) L).w])
    ext s
    have hh := ConcreteCategory.congr_hom h s
    change (baseChangeCoordinate (S := S) L) (NodeTensor.coefficientHom _
        ((baseC (S := S) L).hom s)) = algebraMap S (S ⊗[R] B) s at hh
    rw [NodeTensor.coefficientHom_eq_algebraMap] at hh
    exact hh

/-- The changed chart map carries the exact image of each original node coordinate. -/
theorem baseChangeCoordinate_apply (z : oldA L) :
    (L.baseChange S).coordinate (NodeTensor.coefficientChange (changeC (S := S) L) L.smoothing z) =
      (1 : S) ⊗ₜ[R] L.coordinate z :=
  ConcreteCategory.congr_hom (baseChangeCoordinate_isPushout (S := S) L).w.symm z

/-- Both named branch coordinates are read on the same scalar-extended chart. -/
theorem baseChangeCoordinate_ordered (i : Fin 2) :
    (L.baseChange S).coordinate
      (actualNodeOrderedCoordinate (C' (S := S) L) (L.baseChange S).smoothing i) =
      (1 : S) ⊗ₜ[R] L.coordinate (actualNodeOrderedCoordinate C L.smoothing i) := by
  rw [← baseChangeCoordinate_apply (S := S) L]
  congr 1
  change actualNodeOrderedCoordinate _ (changeC (S := S) L L.smoothing) i =
    NodeTensor.coefficientChange (changeC (S := S) L) L.smoothing
      (actualNodeOrderedCoordinate C L.smoothing i)
  fin_cases i
  · change actualNodeOrderedCoordinate _ (changeC (S := S) L L.smoothing) 0 =
      NodeTensor.coefficientChange (changeC (S := S) L) L.smoothing
        (actualNodeOrderedCoordinate C L.smoothing 0)
    rw [actualNodeOrderedCoordinate_zero, actualNodeOrderedCoordinate_zero]
    exact (NodeTensor.coefficientChange_x (changeC (S := S) L) L.smoothing).symm
  · change actualNodeOrderedCoordinate _ (changeC (S := S) L L.smoothing) 1 =
      NodeTensor.coefficientChange (changeC (S := S) L) L.smoothing
        (actualNodeOrderedCoordinate C L.smoothing 1)
    rw [actualNodeOrderedCoordinate_one, actualNodeOrderedCoordinate_one]
    exact (NodeTensor.coefficientChange_y (changeC (S := S) L) L.smoothing).symm


variable {T : Type} [CommRing T] [Algebra R T]

/-- The new affine refinement acts by the original map on the second tensor factor. -/
def baseChangeRefinementMap (ρ : B →ₐ[R] T) : S ⊗[R] B →ₐ[S] S ⊗[R] T where
  __ := Algebra.TensorProduct.map (AlgHom.id R S) ρ
  commutes' s := by
    change Algebra.TensorProduct.map (AlgHom.id R S) ρ (s ⊗ₜ[R] (1 : B)) =
      s ⊗ₜ[R] (1 : T)
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one]

/-- Scalar change of the original coordinate map is natural for a genuine
étale refinement of its actual affine chart. -/
theorem baseChangeCoordinate_refine (ρ : B →ₐ[R] T) (hρ : ρ.toRingHom.Etale) :
    baseChangeCoordinate (S := S) (L.refine ρ hρ) =
      baseChangeCoordinate (S := S) L ≫
        CommRingCat.ofHom (baseChangeRefinementMap (S := S) ρ).toRingHom := by
  apply (changedNodeGroundPushout (S := S) L).hom_ext
  · apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    change ((L.refine ρ hρ).baseChange S).coordinate
        (NodeTensor.coefficientChange (changeC (S := S) L) L.smoothing z) =
      baseChangeRefinementMap (S := S) ρ
        ((L.baseChange S).coordinate
          (NodeTensor.coefficientChange (changeC (S := S) L) L.smoothing z))
    calc
      _ = (1 : S) ⊗ₜ[R] (L.refine ρ hρ).coordinate z :=
        baseChangeCoordinate_apply (S := S) (L.refine ρ hρ) z
      _ = baseChangeRefinementMap (S := S) ρ ((1 : S) ⊗ₜ[R] L.coordinate z) := rfl
      _ = _ := congrArg (baseChangeRefinementMap (S := S) ρ)
        (baseChangeCoordinate_apply (S := S) L z).symm
  · apply CommRingCat.hom_ext
    apply RingHom.ext
    intro s
    let q := (L.refine ρ hρ).baseChange S
    let p := L.baseChange S
    change q.coordinate (NodeTensor.coefficientHom q.smoothing (q.coefficient s)) =
      baseChangeRefinementMap (S := S) ρ
        (p.coordinate (NodeTensor.coefficientHom p.smoothing (p.coefficient s)))
    rw [NodeTensor.coefficientHom_eq_algebraMap, NodeTensor.coefficientHom_eq_algebraMap]
    calc
      _ = algebraMap S (S ⊗[R] T) s := RingHom.congr_fun q.ground_eq s
      _ = baseChangeRefinementMap (S := S) ρ (algebraMap S (S ⊗[R] B) s) :=
        (AlgHom.commutes (baseChangeRefinementMap (S := S) ρ) s).symm
      _ = _ := congrArg (baseChangeRefinementMap (S := S) ρ)
        (RingHom.congr_fun p.ground_eq s).symm

private theorem chart_equal {Q E F : Type} [CommRing Q] [CommRing E] [CommRing F] [Algebra Q F]
    {x y : ActualAffineRelativeNodeChartMaps Q E F}
    (hs : x.smoothing = y.smoothing) (hc : x.coefficient = y.coefficient)
    (ht : HEq x.coordinate y.coordinate) : x = y := by
  cases x
  cases y
  cases hs
  cases hc
  cases ht
  rfl

/-- Refining after change of base gives the same actual node chart as
changing the original genuine refinement. -/
theorem baseChange_refine (ρ : B →ₐ[R] T) (hρ : ρ.toRingHom.Etale)
    (hρS : (baseChangeRefinementMap (S := S) ρ).toRingHom.Etale) :
    (L.refine ρ hρ).baseChange S = (L.baseChange S).refine (baseChangeRefinementMap ρ) hρS := by
  have h := congrArg CommRingCat.Hom.hom (baseChangeCoordinate_refine (S := S) L ρ hρ)
  change ((L.refine ρ hρ).baseChange S).coordinate =
    (baseChangeRefinementMap (S := S) ρ).toRingHom.comp (L.baseChange S).coordinate at h
  exact chart_equal rfl rfl (heq_of_eq h)

end ActualAffineRelativeNodeChartMaps
end WP.AlgebraicGeometry.UniversalSmoothing
