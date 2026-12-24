import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassZChartRescaleReadout
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassAffineUnitDetection

/-! The affine coordinates detect an actual projective rescaling and its composition. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

variable {R : Type} [CommRing R] {A B A' B' A'' B'' : R}

/-- The weighted unit realises the entire original projective marked isomorphism. -/
def RealisesMarkedCubicIso (e : MarkedCubicIso R A B A' B') (u : Rˣ) : Prop :=
  ∃ (hA : (u : R) ^ 4 * A = A') (hB : (u : R) ^ 6 * B = B'),
    (projectiveRescaleMarkedCubicIso u hA hB : MarkedCubicIso R A B A' B') = e

/-- The original affine coordinate formulas identify a marked cubic isomorphism with the
unique projective rescaling inducing those coordinates. -/
theorem existsUnique_projectiveRescaleMarkedCubicIso_of_affine_readout
    (e : MarkedCubicIso R A B A' B') (u : Rˣ)
    (hA : A' = (u : R) ^ 4 * A) (hB : B' = (u : R) ^ 6 * B)
    (hx : markedCubicIso_affineAlgEquiv R A B A' B' e (zChartAlgebraX A' B') =
      algebraMap R (zChartAlgebra A B) ((u : R) ^ 2) * zChartAlgebraX A B)
    (hy : markedCubicIso_affineAlgEquiv R A B A' B' e (zChartAlgebraY A' B') =
      algebraMap R (zChartAlgebra A B) ((u : R) ^ 3) * zChartAlgebraY A B) :
    ∃! v : Rˣ, RealisesMarkedCubicIso e v := by
  let f : MarkedCubicIso R A B A' B' := projectiveRescaleMarkedCubicIso u hA.symm hB.symm
  have hfx := projectiveRescale_affineX u hA.symm hB.symm
  have hfy := projectiveRescale_affineY u hA.symm hB.symm
  have hf : f = e := markedCubicIso_affineAlgEquiv_injective R A B A' B'
    (zChartAlgebra_equiv_ext (hfx.trans hx.symm) (hfy.trans hy.symm))
  refine ⟨u, ⟨hA.symm, hB.symm, hf⟩, ?_⟩
  rintro v ⟨kA, kB, hk⟩
  have hvx := projectiveRescale_affineX v kA kB
  have hvy := projectiveRescale_affineY v kA kB
  rw [hk] at hvx hvy
  apply zChartAlgebra_weightedCoordinates_injective A B
  exact Prod.ext (hvx.symm.trans hx) (hvy.symm.trans hy)

/-- The actual composition of marked transition maps acts by the product of their original units. -/
theorem RealisesMarkedCubicIso.trans
    {e : MarkedCubicIso R A B A' B'} {e' : MarkedCubicIso R A' B' A'' B''}
    {u v : Rˣ} (hu : RealisesMarkedCubicIso e u) (hv : RealisesMarkedCubicIso e' v) :
    RealisesMarkedCubicIso (e.trans e') (v * u) := by
  obtain ⟨hA, hB, he⟩ := hu
  obtain ⟨kA, kB, he'⟩ := hv
  have lA : ((v * u : Rˣ) : R) ^ 4 * A = A'' := by
    rw [Units.val_mul, mul_pow, mul_assoc, hA, kA]
  have lB : ((v * u : Rˣ) : R) ^ 6 * B = B'' := by
    rw [Units.val_mul, mul_pow, mul_assoc, hB, kB]
  refine ⟨lA, lB, ?_⟩
  rw [← he, ← he']
  apply MarkedFamilyIso.ext_iso
  exact (projectiveRescaleOfCoefficients_comp u v A B A' B' A'' B'' hA hB kA kB lA lB).symm

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
