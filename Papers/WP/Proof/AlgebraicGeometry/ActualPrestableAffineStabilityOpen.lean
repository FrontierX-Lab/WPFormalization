import Papers.WP.Proof.AlgebraicGeometry.ActualConstructibleLocalizationOpen
import Papers.WP.Proof.AlgebraicGeometry.ActualPrestableLocalStability
import Papers.WP.Proof.AlgebraicGeometry.ActualStablePointedDescent

/-! The geometric stability locus of a prestable family is open over
every affine Noetherian complex base in the stable range. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1

namespace WP.AlgebraicGeometry.MarkedCurves.PrestableLog

open Topology

variable {g n : ℕ} {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra ℂ R]

private abbrev SP (D : Type) [CommRing D] := Spec (CommRingCat.of D)

variable (F : PointedPrestableFamily (SP R) g n)

include R in
theorem stable_at_prime (hr : 2 < 2 * g + n) (p : PrimeSpectrum R)
    (hp : p ∈ actualStableModelFieldLocus F) :
    HasFiniteGeometricAutomorphisms
      (cartesianPrestableFamily F (Spec.algebraMap R (Localization.AtPrime p.asIdeal))) := by
  let B := Localization.AtPrime p.asIdeal
  let _ : Algebra ℂ B := ((algebraMap R B).comp (algebraMap ℂ R)).toAlgebra
  let a := Spec.algebraMap R B
  have h : a (IsLocalRing.closedPoint B) = p :=
    PrimeSpectrum.ext (Localization.AtPrime.under_maximalIdeal (I := p.asIdeal))
  apply stable_local _ hr
  intro K _ _ y hy
  apply (actualFibreFinite_cartesian_iff F a y).mpr
  apply hp K
  change a (y (IsLocalRing.closedPoint K)) = p
  rw [hy, h]

theorem affine_open (hr : 2 < 2 * g + n) : IsOpen (actualStableModelFieldLocus F) := by
  refine isOpen_iff_forall_mem_open.mpr ?_
  intro p hp
  let B := Localization.AtPrime p.asIdeal
  let b := Spec.algebraMap R B
  let H : StableMarkedCurveFamily (SP B) g n :=
    ⟨cartesianPrestableFamily F b, stable_at_prime F hr p hp⟩
  obtain ⟨C, hC, hB, hsub⟩ := exists_constructibleImageCover (algebraMap R B)
    (fun y => y ∈ actualStableModelFieldLocus F) (by
      intro x
      refine exists_actualStableModel_constructibleStratum (actualGenericStableOpen_of_range hr)
        H b F (pullbackSymmetry _ _) (pullbackSymmetry_hom_comp_fst _ _) ?_ (b x) ⟨x, rfl⟩
      intro i
      rw [pullbackSymmetry_hom_comp_snd]
      exact cartesianMarks_fst F.projection b F.marks F.section_eq i)
  obtain ⟨V, hv, hz, hin⟩ := constructible_neighbourhood p C hC hB
  exact ⟨V, fun x hx => hsub x (hin hx), hv, hz⟩

end WP.AlgebraicGeometry.MarkedCurves.PrestableLog
