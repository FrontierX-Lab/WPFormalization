import Papers.WP.Proof.AlgebraicGeometry.ActualExclusiveReciprocalPencil
import Papers.WP.Proof.AlgebraicGeometry.ActualPrestableComponentFiniteMap

/-! A relative finite line on the original curve with a prescribed complement. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.RelativeP1 WP.Geometry.NonzeroProjectiveLine
open scoped WP.Geometry.RelativeP1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] [Algebra ℚ R] [IsLocalRing R] {g n m : ℕ}
  (F : PointedPrestableFamily (Spec (CommRingCat.of R)) g n)
  (U : Fin m → F.curve.Opens) (B : F.curve.Opens)
  (K : Type) [Field K] [IsAlgClosed K] [Algebra R K]
  [Algebra (IsLocalRing.ResidueField R) K] [IsScalarTower R (IsLocalRing.ResidueField R) K]

private abbrev b := Spec.map (CommRingCat.ofHom (algebraMap R K))

set_option maxHeartbeats 1450000 in
-- The component test uses the actual closed field point and the original relative target.
/-- A function with the given simultaneous double poles gives a finite pencil when
its polar support and its domain meet every component of one geometric closed fibre.
In particular the original complement is affine over the whole local ring. -/
theorem exists_actualPrestableExclusiveFiniteLine
    (hU : iSup U = ⊤) (hOff : ∀ i j, i ≠ j → U i ⊓ U j ≤ B)
    (t : ∀ i, Γ(F.curve, U i)) (ht : ∀ i, F.curve.basicOpen (t i) = U i ⊓ B)
    (f : Γ(F.curve, B)) (hf : ∀ i, ∃ a : Γ(F.curve, U i),
      actualPoleRestrict (show U i ⊓ B ≤ U i from inf_le_left) (t i) ^ 2 *
        actualPoleRestrict inf_le_right f = actualPoleRestrict inf_le_left (1 + t i * a))
    (hMeets : ∀ Z ∈ irreducibleComponents ↥(pullback F.projection (b (R := R) K) : Scheme.{0}),
      ∃ x ∈ Z, ∃ y ∈ Z, pullback.fst F.projection (b (R := R) K) x ∈ B ∧
        pullback.fst F.projection (b (R := R) K) y ∉ B) :
    IsAffineOpen B ∧
      let ρ := (algebraMap ℚ R).comp (Polynomial.evalRingHom (0 : ℚ))
      ∃ e : F.curve ⟶ Line ℚ R ρ, e ≫ toBase ℚ R ρ = F.projection ∧ IsFinite e ∧
        e ⁻¹ᵁ (polynomialChart ℚ R ρ true).opensRange = B := by
  let ρ := (algebraMap ℚ R).comp (Polynomial.evalRingHom (0 : ℚ))
  obtain ⟨e, he, hB⟩ :=
    exists_actualExclusiveRelativePolePencil U B ℚ ρ F.projection hU hOff t ht f hf
  let : IsProper (lineStructureMorphism ℚ) :=
    WP.Geometry.ProjectiveLineRigidity.lineStructure_proper ℚ
  let : IsSeparated (toBase ℚ R ρ) := by
    change IsSeparated (pullback.snd (lineStructureMorphism ℚ) (basePoint ℚ R ρ))
    infer_instance
  let z := IsLocalRing.closedPoint K
  let k := IsLocalRing.ResidueField R
  have hz : b (R := R) K z = IsLocalRing.closedPoint R := by
    apply PrimeSpectrum.ext
    change (IsLocalRing.maximalIdeal K).comap (algebraMap R K) = IsLocalRing.maximalIdeal R
    rw [IsLocalRing.maximalIdeal_eq_bot, ← RingHom.ker_eq_comap_bot,
      IsScalarTower.algebraMap_eq R k K, RingHom.ker_comp_of_injective _ (algebraMap k K).injective,
      IsLocalRing.ResidueField.algebraMap_eq, IsLocalRing.ker_residue]
  let : IsFinite e := actualPrestableRelativeMap_finite_of_closed_chart F (toBase ℚ R ρ) e he
    (polynomialChart ℚ R ρ true).opensRange B hB (b (R := R) K) z hz hMeets
  refine ⟨?_, e, he, inferInstance, hB⟩
  rw [← hB]
  exact (isAffineOpen_opensRange (polynomialChart ℚ R ρ true)).preimage e

end WP.AlgebraicGeometry.MarkedCurves
