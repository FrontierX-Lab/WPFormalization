import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeNodeSupport

/-! The local exact sequence of the actual node over the smoothing divisor. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.Geometry.NodeAlgebra
open WP.AlgebraicGeometry.UniversalSmoothing WP.AlgebraicGeometry.UniversalSmoothing.NodeTensor
open WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry.UniversalSmoothing.GRR

variable {R : Type} [CommRing R] (a : R)
local notation "T" => NodeTensor.CoordinateRing R a

def standard : ActualAffineRelativeNodeChartMaps R R (T) where
  smoothing := a
  coefficient := RingHom.id R
  coordinate := RingHom.id _
  coefficient_etale := RingHom.etale_algebraMap.mpr inferInstance
  coordinate_etale := RingHom.etale_algebraMap.mpr inferInstance
  ground_eq := rfl

def residueMap : (T) →ₗ[R] (R ⧸ baseIdeal a) :=
  (branchEquiv a).toLinearMap.comp ((branchIdeal a).mkQ.restrictScalars R)

theorem residue_exact :
    Function.Exact (actualAffineNodeDifferentialFrame (standard a)) (residueMap a) := by
  intro b
  rw [← fundamental_exact (standard a)]
  exact map_eq_zero_iff _ (branchEquiv a).injective

theorem residue_onto : Function.Surjective (residueMap a) :=
  (branchEquiv a).surjective.comp (branchIdeal a).mkQ_surjective

end WP.AlgebraicGeometry.UniversalSmoothing.GRR

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Smoothing

open Forget.Fibre.Jet PencilSlice StableMarkedFamilyOver Forget.Fibre StableReal
local notation "k" => Spec (CommRingCat.of ℂ)
local notation "o" => IsLocalRing.closedPoint ℂ

attribute [local instance] ActualRelativeStandardNodeChart.coeffRing
  ActualRelativeStandardNodeChart.vEtale ActualRelativeStandardNodeChart.nEtale


variable {g n : ℕ} (h : 2 < 2 * g + n) (i : Charts h)
local notation "F" => StableMarkedFamilyOver.family (families h i)
local notation "p" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable (F))



open GRR

set_option maxHeartbeats 1300000 in
-- Instantiate the coefficient localization selected for this singular point.
theorem smoothing_sequence (s : k ⟶ (families h i).base) (hs : s ≫ (families h i).ground = 𝟙 _)
    (z : k ⟶ pullback (p) s) (hz : z ≫ pullback.snd (p) s = 𝟙 _)
    (hn : ¬ SmoothAt (pullback.snd (p) s) (z o)) :
    ∃ (Z : Scheme.{0}) (j : Z ⟶ (F).prestable.curve)
      (C : ActualRelativeStandardNodeChart (p) j) (m : k ⟶ Z) (r : C.coeff),
      Etale j ∧ m ≫ j = z ≫ pullback.fst (p) s ∧ pull (special C m) r ≠ 0 ∧
        let S := Localization.Away r
        let a := algebraMap C.coeff S C.smoothing
        Function.Injective (actualAffineNodeDifferentialFrame (standard a)) ∧
        Function.Exact (actualAffineNodeDifferentialFrame (standard a)) (residueMap a) ∧
        Function.Surjective (residueMap a) := by
  obtain ⟨Z,j,C,m,r,hj,hm,hr,ha,_⟩ := node_atlas h i s hs z hz hn
  let a := algebraMap C.coeff (Localization.Away r) C.smoothing
  exact ⟨Z,j,C,m,r,hj,hm,hr,chart_injective (standard a) ha,residue_exact a,residue_onto a⟩

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Smoothing
