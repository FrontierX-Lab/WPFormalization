import Papers.WP.Proof.AlgebraicGeometry.ActualIntegralCoverFibreChart

/-! Relative normalization in a reduced generic source has geometrically reduced fibres. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover

variable {R K : Type} [CommRing R] [IsDomain R] [ValuationRing R] [Field K]
    [Algebra R K] [IsFractionRing R K] {X Y D N : Scheme.{0}}

local notation "V" => Spec (CommRingCat.of R)
local notation "k" => Spec (CommRingCat.of K)
local notation "η" => Spec.algebraMap R K


variable [IsAlgClosed K]

set_option maxHeartbeats 1200000 in
-- Identify sections on inverse images of the target affine charts in each geometric fibre.
theorem fibre_reduced [IsReduced X] (p : D ⟶ V) (F : X ⟶ D) [IsAffineHom F] (π : X ⟶ k)
    (he : F ≫ p = π ≫ η) (L : Type) [Field L] [Algebra R L] :
    IsReduced (pullback (F.fromNormalization ≫ p) (Spec.algebraMap R L)) := by
  let v := F.fromNormalization
  let g := v ≫ p
  let y := Spec.algebraMap R L
  let Z := pullback g y
  let r : Z ⟶ F.normalization := pullback.fst g y
  let W (U : D.affineOpens) : Z.Opens := r ⁻¹ᵁ v ⁻¹ᵁ U.val
  have hw : TopologicalSpace.IsOpenCover W :=
    D.isBasis_affineOpens.isOpenCover.comap (r ≫ v).base.hom
  apply +allowSynthFailures @IsReduced.of_openCover (𝒰 := Z.openCoverOfIsOpenCover W hw)
  intro U
  change IsReduced (W U).toScheme
  have hu : IsAffineOpen U.val := U.property
  have hv := hu.preimage v
  have : IsAffineHom y := inferInstance
  have : IsAffineHom r := MorphismProperty.pullback_fst g y inferInstance
  have hr : IsAffineOpen (W U) := hv.preimage r
  have hs := fibre_square (IsPullback.of_hasPullback g y) _ hv
  have : _root_.IsReduced Γ(Z, W U) := reduced_pushout K _ _ _ hs (chart_radical p F π he _ hu)
  exact isReduced_of_isOpenImmersion hr.isoSpec.hom

theorem geometrically_reduced [IsReduced X] (p : D ⟶ V) (F : X ⟶ D) [IsAffineHom F]
    (π : X ⟶ k) (he : F ≫ p = π ≫ η) : GeometricallyReduced (F.fromNormalization ≫ p) := by
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr ?_⟩
  intro L _ y
  obtain ⟨φ, rfl⟩ := Spec.map_surjective y
  let _ := φ.hom.toAlgebra
  exact fibre_reduced p F π he L


end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
