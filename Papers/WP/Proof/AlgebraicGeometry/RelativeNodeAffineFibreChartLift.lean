import Papers.WP.Proof.AlgebraicGeometry.RelativeStandardEtaleChartLift
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! The actual nodal fibre source chart can be lifted over the original ambient affine family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Algebra IsLocalRing TensorProduct

namespace WP.AlgebraicGeometry

/-- An actual étale affine chart of a closed fibre lifts near its original point to a true standard étale chart of the total affine family, preserving the original fibre window. -/
theorem relativeNodeAffineFibreChartLift
    {R A U : Type*} [CommRing R] [CommRing A] [CommRing U] [Algebra R A]
    (m : Ideal R) [Algebra (A ⧸ m.map (algebraMap R A)) U]
    [Etale (A ⧸ m.map (algebraMap R A)) U] (x : PrimeSpectrum U) :
    ∃ d ∉ x.asIdeal, ∃ Q : StandardEtalePair A,
      Nonempty (((A ⧸ m.map (algebraMap R A)) ⊗[A] Q.Ring) ≃ₐ[A ⧸ m.map (algebraMap R A)]
        Localization.Away d) ∧
      ∃ y : PrimeSpectrum (Localization.Away d),
        PrimeSpectrum.comap (algebraMap U (Localization.Away d)) y = x := by
  let V := A ⧸ m.map (algebraMap R A)
  obtain ⟨d, hd, hStd⟩ := IsEtaleAt.exists_isStandardEtale (R := V) x.asIdeal
  let P : StandardEtalePresentation V (Localization.Away d) :=
    hStd.nonempty_standardEtalePresentation.some
  obtain ⟨Q, equiv⟩ := standardEtalePresentation_lift
    (show Function.Surjective (algebraMap A V) from Ideal.Quotient.mk_surjective) P
  refine ⟨d, hd, Q, equiv, ?_⟩
  have hx : x ∈ Set.range (PrimeSpectrum.comap (algebraMap U (Localization.Away d))) := by
    rw [PrimeSpectrum.localization_away_comap_range (Localization.Away d) d]
    exact hd
  exact hx

end WP.AlgebraicGeometry
