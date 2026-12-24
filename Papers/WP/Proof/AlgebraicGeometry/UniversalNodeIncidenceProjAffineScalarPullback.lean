import Papers.WP.Proof.AlgebraicGeometry.HomogeneousAwayScalarChange
import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeIncidenceDegreewiseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualNodeIncidenceProjExpandedComparison
import Papers.WP.Proof.AlgebraicGeometry.CartesianSquareOpenCover
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.AlgebraicGeometry.Pullbacks

/-! The actual two standard affine charts commute with arbitrary changes of the original ring. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousLocalization WP.Geometry.NodeAlgebra
open scoped TensorProduct

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

variable {B : Type} [CommRing B] (u v : B)

local instance affineChangeOriginalRingCommRing : CommRing (OriginalRing u v) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing B (u * v)))

private abbrev R := OriginalRing u v
private abbrev Q := GradedIncidenceAlgebra u v
private abbrev G := gradedIncidenceGrading u v

local instance affineChangeOriginalQuotientCommRing : CommRing (Q u v) :=
  Ideal.Quotient.commRing (gradedIncidenceIdeal u v)
local instance affineChangeOriginalQuotientGraded : GradedAlgebra (G u v) :=
  gradedIncidenceQuotientGradedAlgebra u v

variable (S : Type) [CommRing S] [Algebra (R u v) S]

private abbrev Q' := ExtendedGradedIncidenceAlgebra u v S
private abbrev H := extendedGradedIncidenceGrading u v S
private abbrev coefficientGradedMap := gradedIncidenceAlgebraScalarChangeMap u v S

local instance affineChangeExtendedGradedAlgebra : GradedAlgebra (H u v S) :=
  extendedGradedIncidenceQuotientGradedAlgebra u v S

private abbrev x (i : Fin 2) := Ideal.Quotient.mk (gradedIncidenceIdeal u v) (MvPolynomial.X i)
private abbrev chart (i : Fin 2) := Away (G u v) (x u v i)
private abbrev changedChart (i : Fin 2) := Away (H u v S) (coefficientGradedMap u v S (x u v i))

local instance affineChangeOriginalChartAlgebra (i : Fin 2) : Algebra (R u v) (chart u v i) :=
  ((fromZeroRingHom (G u v) _).comp (algebraMap (R u v) (G u v 0))).toAlgebra

local instance affineChangeExtendedChartAlgebra (i : Fin 2) : Algebra S (changedChart u v S i) :=
  ((fromZeroRingHom (H u v S) _).comp (algebraMap S (H u v S 0))).toAlgebra

private abbrev changedChartMap (i : Fin 2) : chart u v i →+* changedChart u v S i :=
  Away.map (coefficientGradedMap u v S) (x u v i)

/-- The exact coefficient change isomorphism of the degree-zero localization on each affine chart. -/
def incidenceProjChartScalarChange (i : Fin 2) : S ⊗[R u v] chart u v i ≃ₐ[S] changedChart u v S i :=
  homogeneousAwayScalarChange (R := R u v) (S := S) (A := Q u v) (B := Q' u v S)
    (G u v) (H u v S) (coefficientGradedMap u v S) (a := x u v i)
    (gradedIncidence_variable_degreeOne u v i) (gradedIncidenceDegreeScalarChange u v S)
    (gradedIncidenceDegreeScalarChange_tmul u v S)

/-- Its defining evaluation uses exactly the original localization map and the new coefficients. -/
theorem incidenceProjChartScalarChange_tmul (i : Fin 2) (s : S) (z : chart u v i) :
    incidenceProjChartScalarChange u v S i (s ⊗ₜ[R u v] z) =
      algebraMap S (changedChart u v S i) s * changedChartMap u v S i z :=
  homogeneousAwayScalarChange_tmul (R := R u v) (S := S) (A := Q u v) (B := Q' u v S)
    (G u v) (H u v S) (coefficientGradedMap u v S) (a := x u v i)
    (gradedIncidence_variable_degreeOne u v i) (gradedIncidenceDegreeScalarChange u v S)
    (gradedIncidenceDegreeScalarChange_tmul u v S) s z

/-- The changed affine chart is the actual ring pushout. -/
theorem incidenceProjChartScalarChange_isPushout (i : Fin 2) :
    IsPushout (CommRingCat.ofHom (algebraMap (R u v) (chart u v i))) (CommRingCat.ofHom (algebraMap (R u v) S))
      (CommRingCat.ofHom (changedChartMap u v S i)) (CommRingCat.ofHom (algebraMap S (changedChart u v S i))) := by
  refine (CommRingCat.isPushout_tensorProduct (R u v) S (chart u v i)).flip.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (incidenceProjChartScalarChange u v S i).toRingEquiv.toCommRingCatIso (by simp) (by simp) ?_ ?_
  · apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    change incidenceProjChartScalarChange u v S i ((1 : S) ⊗ₜ[R u v] z) = changedChartMap u v S i z
    rw [incidenceProjChartScalarChange_tmul, map_one, one_mul]
  · apply CommRingCat.hom_ext
    apply RingHom.ext
    intro s
    change incidenceProjChartScalarChange u v S i (s ⊗ₜ[R u v] (1 : chart u v i)) =
      algebraMap S (changedChart u v S i) s
    rw [incidenceProjChartScalarChange_tmul, map_one, mul_one]

/-- The corresponding actual affine chart square is Cartesian. -/
theorem incidenceProjChartScalarChange_isPullback (i : Fin 2) :
    IsPullback (Spec.map (CommRingCat.ofHom (changedChartMap u v S i)))
      (Spec.map (CommRingCat.ofHom (algebraMap S (changedChart u v S i))))
      (Spec.map (CommRingCat.ofHom (algebraMap (R u v) (chart u v i))))
      (Spec.map (CommRingCat.ofHom (algebraMap (R u v) S))) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (incidenceProjChartScalarChange_isPushout u v S i)

private def standardIncidenceOpen (i : Fin 2) : Spec (CommRingCat.of (chart u v i)) ⟶ markedNodeIncidenceProj u v :=
  Proj.awayι (G u v) (x u v i) (gradedIncidence_variable_degreeOne u v i) Nat.zero_lt_one

private def changedIncidenceOpen (i : Fin 2) : Spec (CommRingCat.of (changedChart u v S i)) ⟶ extendedMarkedNodeIncidenceProj u v S :=
  Proj.awayι (H u v S) (coefficientGradedMap u v S (x u v i))
    ((coefficientGradedMap u v S).map_mem (gradedIncidence_variable_degreeOne u v i)) Nat.zero_lt_one

local instance affineChangeStandardOpenImmersion (i : Fin 2) : IsOpenImmersion (standardIncidenceOpen u v i) := by
  unfold standardIncidenceOpen
  infer_instance

local instance affineChangeExtendedOpenImmersion (i : Fin 2) : IsOpenImmersion (changedIncidenceOpen u v S i) := by
  unfold changedIncidenceOpen
  infer_instance

private theorem changedIncidenceOpen_pullback (i : Fin 2) :
    IsPullback (Spec.map (CommRingCat.ofHom (changedChartMap u v S i))) (changedIncidenceOpen u v S i)
      (standardIncidenceOpen u v i) (extendedMarkedNodeIncidenceProj_toOriginal u v S) := by
  apply IsOpenImmersion.isPullback
  · unfold standardIncidenceOpen changedIncidenceOpen extendedMarkedNodeIncidenceProj_toOriginal
    exact Proj.awayι_comp_map _ _ Nat.zero_lt_one _ (gradedIncidence_variable_degreeOne u v i)
  · unfold standardIncidenceOpen changedIncidenceOpen extendedMarkedNodeIncidenceProj_toOriginal
    rw [Proj.opensRange_awayι, Proj.opensRange_awayι, Proj.map_preimage_basicOpen]

private theorem standardIncidenceOpen_toBase (i : Fin 2) :
    standardIncidenceOpen u v i ≫ markedNodeIncidenceProj_toOriginal u v =
      Spec.map (CommRingCat.ofHom (algebraMap (R u v) (chart u v i))) := by
  change Proj.awayι (G u v) _ _ Nat.zero_lt_one ≫
    (Proj.toSpecZero (G u v) ≫ Spec.map (CommRingCat.ofHom (algebraMap (R u v) (G u v 0)))) = _
  rw [← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
  rfl

private theorem changedIncidenceOpen_toBase (i : Fin 2) :
    changedIncidenceOpen u v S i ≫ extendedMarkedNodeIncidenceProj_toBase u v S =
      Spec.map (CommRingCat.ofHom (algebraMap S (changedChart u v S i))) := by
  change Proj.awayι (H u v S) _ _ Nat.zero_lt_one ≫
    (Proj.toSpecZero (H u v S) ≫ Spec.map (CommRingCat.ofHom (algebraMap S (H u v S 0)))) = _
  rw [← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
  rfl

private def incidenceStandardCover : (markedNodeIncidenceProj u v).OpenCover :=
  Scheme.Cover.mkOfCovers (Fin 2) (fun i => Spec (CommRingCat.of (chart u v i))) (standardIncidenceOpen u v)
    (by
      intro p
      have hp : p ∈ ⨆ i, markedNodeIncidenceProj_open u v i := by rw [markedNodeIncidenceProj_cover]; trivial
      obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hp
      refine ⟨i, ?_⟩
      change p ∈ (standardIncidenceOpen u v i).opensRange
      unfold standardIncidenceOpen
      rw [Proj.opensRange_awayι]
      exact hi)
    (fun _ => inferInstance)

/-- The actual homogeneous marked incidence Proj commutes with arbitrary affine coefficient change. -/
theorem extendedMarkedNodeIncidenceProj_isPullback :
    IsPullback (extendedMarkedNodeIncidenceProj_toOriginal u v S) (extendedMarkedNodeIncidenceProj_toBase u v S)
      (markedNodeIncidenceProj_toOriginal u v) (Spec.map (CommRingCat.ofHom (algebraMap (R u v) S))) := by
  apply isPullback_of_openCover_upperRight ⟨extendedMarkedNodeIncidenceProj_scalar_square u v S⟩
    (incidenceStandardCover u v)
  intro i
  change Fin 2 at i
  change IsPullback (pullback.snd (extendedMarkedNodeIncidenceProj_toOriginal u v S) (standardIncidenceOpen u v i))
    (pullback.fst (extendedMarkedNodeIncidenceProj_toOriginal u v S) (standardIncidenceOpen u v i) ≫
      extendedMarkedNodeIncidenceProj_toBase u v S)
    (standardIncidenceOpen u v i ≫ markedNodeIncidenceProj_toOriginal u v)
    (Spec.map (CommRingCat.ofHom (algebraMap (R u v) S)))
  have h := (changedIncidenceOpen_pullback u v S i).flip
  have h' : IsPullback (Spec.map (CommRingCat.ofHom (changedChartMap u v S i)))
      (changedIncidenceOpen u v S i ≫ extendedMarkedNodeIncidenceProj_toBase u v S)
      (standardIncidenceOpen u v i ≫ markedNodeIncidenceProj_toOriginal u v)
      (Spec.map (CommRingCat.ofHom (algebraMap (R u v) S))) := by
    rw [changedIncidenceOpen_toBase, standardIncidenceOpen_toBase]
    exact incidenceProjChartScalarChange_isPullback u v S i
  refine h'.of_iso h.isoPullback (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp) (by simp)
  · rw [Iso.refl_hom, Category.comp_id, h.isoPullback_hom_snd]
  · rw [Iso.refl_hom, Category.comp_id, ← Category.assoc, h.isoPullback_hom_fst]

/-- The canonical comparison with the original expanded scheme is an isomorphism after every affine change. -/
theorem extendedMarkedNodeIncidenceProj_toExpanded_isIso : IsIso (extendedMarkedNodeIncidenceProj_toExpanded u v S) := by
  have h := extendedMarkedNodeIncidenceProj_isPullback u v S
  have h' : IsPullback (extendedMarkedNodeIncidenceProj_toOriginal u v S ≫ (expandedIncidenceProjIso u v).inv)
      (extendedMarkedNodeIncidenceProj_toBase u v S) (contraction u v)
      (Spec.map (CommRingCat.ofHom (algebraMap (R u v) S))) := by
    refine h.of_iso (Iso.refl _) (expandedIncidenceProjIso u v).symm (Iso.refl _) (Iso.refl _) (by simp) (by simp) ?_ (by simp)
    rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, ← expandedIncidenceProjIso_toOriginal u v, Iso.inv_hom_id_assoc]
  have he : extendedMarkedNodeIncidenceProj_toExpanded u v S = h'.isoPullback.hom := by
    apply pullback.hom_ext
    · rw [extendedMarkedNodeIncidenceProj_toExpanded_fst, h'.isoPullback_hom_fst]
    · exact (extendedMarkedNodeIncidenceProj_toExpanded_snd u v S).trans (h'.isoPullback_hom_snd).symm
  rw [he]
  infer_instance

end WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
