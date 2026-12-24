import Papers.WP.Proof.AlgebraicGeometry.ActualGeometricPoleCech
import Papers.WP.Proof.AlgebraicGeometry.ActualStructureCechMarkedEvaluation
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! A relative correction on the given prestable curve, using a basis on just its closed fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite TensorProduct
open WP.Geometry.GroundSections WP.Geometry.Prestable WP.AlgebraicGeometry
open WP.AlgebraicGeometry.AffineH1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] [Algebra ℚ R] [IsLocalRing R] [IsNoetherianRing R]
  {g n m : ℕ} (F : PointedPrestableFamily (Spec (CommRingCat.of R)) g n)
  (U : Fin m → F.curve.Opens) (hU : iSup U = ⊤) (hAff : ∀ j, IsAffineOpen (U j))

private abbrev A := (affineGroundModuleSheafFunctor F.projection).obj
  (SheafOfModules.unit F.curve.ringCatSheaf)
private abbrev C := actualPrestablePoleCech F U
private abbrev d (j : ℕ) := ((C F U).d j (j + 1)).hom
private abbrev k := IsLocalRing.ResidueField R

variable (c : (Fin g → R) →ₗ[R] (C F U).X 1) (hc : ∀ v, d F U 1 (c v) = 0)

include hU hAff

set_option maxHeartbeats 2900000 in
-- The field extension and the actual family comparison occur inside the residue exactness proof.
/-- For a family of any genus test the g original cocycles over any field extension
of the closed point. Independence modulo coboundaries there gives a correction over
the base ring with prescribed regular value at a chosen section. -/
theorem exists_actualPrestablePoleCorrection
    (s : Spec (CommRingCat.of R) ⟶ F.curve) (hs : s ≫ F.projection = 𝟙 _)
    (K : Type) [Field K] [Algebra R K] [Algebra (k (R := R)) K]
    [IsScalarTower R (k (R := R)) K]
    (hind : Function.Injective (actualPoleScalarClassMap (C F U) K c hc)) :
    ∃ e : (C F U).X 0 →ₗ[R] R,
      (∀ b, e (actualFiniteOrderedCech_topCochain (A F) U b) = evaluation s b) ∧
      ∀ z, d F U 1 z = 0 → ∀ a : R, ∃ x v, d F U 0 x + c v = z ∧ e x = a := by
  let : IsProper F.projection := F.proper
  let : Flat F.projection := F.flat
  let : F.curve.IsSeparated := ⟨by rw [← terminal.comp_from F.projection]; infer_instance⟩
  let i := actualStructureOrderedCechAugmentation F.projection U
  obtain ⟨e, hsection, he⟩ := exists_actualStructureCechMarkedEvaluation F.projection s hs U hU
  have hFlat (j : ℕ) : Module.Flat R ((C F U).X j) :=
    actualStructureAugmentedOrderedCech_flat F.projection U hAff (j + 1)
  have h₀ := (actualPrestablePoleCech_constants_and_rank F U hU hAff K).1
  have hK := actualNormalizedPoleTensor_injective_of_independent (C F U) K i e c hc he h₀ hind
  have hclosed := (actualPoleTensor_injective_iff_tower (k (R := R)) K
    (((d F U 0).prod e).coprod (c.prod (0 : (Fin g → R) →ₗ[R] R)))).mpr hK
  have hexact (q : Ideal R) [q.IsPrime] :
      actualCochainScalarExact (actualNormalizedPoleComplex (C F U) e c hc) q.ResidueField := by
    let D := q.ResidueField
    let L := AlgebraicClosure D
    let : CharZero D := charZero_of_injective_ringHom
      ((algebraMap R D).comp (algebraMap ℚ R)).injective
    obtain ⟨hi, hfinite, hrank⟩ := actualPrestablePoleCech_constants_and_rank F U hU hAff L
    let : Module.Finite L (ActualPoleScalarH1 (C F U) L) := hfinite
    let b := (Pi.basisFun R (Fin g)).baseChange L
    let : Module.Finite L (L ⊗[R] (Fin g → R)) := Module.Finite.of_basis b
    have hdim : Module.finrank L (L ⊗[R] (Fin g → R)) =
        Module.finrank L (ActualPoleScalarH1 (C F U) L) := by
      rw [Module.finrank_eq_card_basis b, Fintype.card_fin, hrank]
    exact actualNormalizedPoleComplex_residueExact_of_geometric
      (C F U) L i e c hc hFlat he hclosed q hi hdim (actualPrestablePoleCech_higherExact F U hAff L)
  exact ⟨e, hsection, exists_actualNormalizedPoleCorrection (C F U) e c hc hFlat hexact⟩

end WP.AlgebraicGeometry.MarkedCurves
