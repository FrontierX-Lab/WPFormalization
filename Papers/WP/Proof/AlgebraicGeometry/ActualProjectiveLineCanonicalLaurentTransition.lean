import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalFrameOverlapDifferentialReadout
import Papers.WP.Proof.AlgebraicGeometry.ActualProjectiveLineCotangentAtlas

/-! The canonical frame comparison on the original Laurent overlap of the projective line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.AlgebraicGeometry.MarkedCurves WP.AlgebraicGeometry.ProjectiveH1
open scoped WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents

namespace WP.AlgebraicGeometry.MarkedCurves

variable (K : Type) [Field K]

private abbrev X := projectiveLine K
private abbrev F (b : Bool) := actualProjectiveLineCotangentChart K b
private abbrev W := (F K true).originalOpen ⊓ (F K false).originalOpen
private abbrev L := Spec (CommRingCat.of (LaurentPolynomial K))
private abbrev c (b : Bool) := Spec.map (CommRingCat.ofHom (lineLaurentPolynomial K b))
private abbrev j := c K true ≫ linePolynomialChart K true

private theorem overlapAffine : IsAffineOpen (W K) := by
  let _ := WP.Geometry.ProjectiveLineRigidity.lineStructure_proper K
  let _ : (X K).IsSeparated := ⟨by
    rw [← terminal.comp_from (lineStructureMorphism K)]
    infer_instance⟩
  exact (F K true).originalOpen_isAffine.inf (F K false).originalOpen_isAffine

private theorem overlap_range : Set.range (j K) = (W K : Set (X K)) := by
  let H := lineLaurent_isPullback K
  have h : H.isoPullback.hom ≫
      pullback.fst (linePolynomialChart K true) (linePolynomialChart K false) ≫
        linePolynomialChart K true = j K := by
    rw [← Category.assoc, H.isoPullback_hom_fst]
  rw [← h]
  change Set.range ((pullback.fst (linePolynomialChart K true) (linePolynomialChart K false) ≫
    linePolynomialChart K true) ∘ H.isoPullback.hom) = _
  rw [Set.range_comp, (Scheme.Hom.surjective H.isoPullback.hom).range_eq, Set.image_univ]
  exact IsOpenImmersion.range_pullback_to_base_of_left _ _

private def chartIso : L K ≅ Spec Γ(X K, W K) :=
  IsOpenImmersion.isoOfRangeEq (j K) (overlapAffine K).fromSpec
    ((overlap_range K).trans (overlapAffine K).range_fromSpec.symm)

/-- The original ring of functions on the affine overlap is read in its Laurent chart. -/
def actualProjectiveLineCanonicalLaurentReadout : Γ(X K, W K) →+* LaurentPolynomial K :=
  (Spec.preimage (chartIso K).hom).hom

private abbrev ρ := actualProjectiveLineCanonicalLaurentReadout K

/-- The Laurent readout retains all coefficients of the original affine overlap. -/
theorem actualProjectiveLineCanonicalLaurentReadout_injective : Function.Injective (ρ K) := by
  apply Function.LeftInverse.injective (g := fun a => (Spec.preimage (chartIso K).inv) a)
  intro a
  have h := Spec.preimage_comp (chartIso K).inv (chartIso K).hom
  rw [Iso.inv_hom_id, Spec.preimage_id] at h
  exact ConcreteCategory.congr_hom h.symm a

private theorem chartIso_fac (b : Bool) (hb : W K ≤ (F K b).originalOpen) :
    (chartIso K).hom ≫ (F K b).fromAffineOpen (overlapAffine K) hb = c K b := by
  apply (cancel_mono (linePolynomialChart K b)).mp
  have hC : (chartIso K).hom ≫ (overlapAffine K).fromSpec = j K :=
    IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  change (_ ≫ _) ≫ (F K b).toOriginal = c K b ≫ linePolynomialChart K b
  rw [Category.assoc, (F K b).fromAffineOpen_comp, hC]
  cases b
  · exact (lineLaurent_square K).symm
  · rfl

/-- The original polynomial coordinate restricts to the Laurent coordinate or its inverse. -/
theorem actualProjectiveLineCanonicalLaurentReadout_coordinate (b : Bool)
    (hb : W K ≤ (F K b).originalOpen) :
    ρ K ((Spec.preimage ((F K b).fromAffineOpen (overlapAffine K) hb)) Polynomial.X) =
      LaurentPolynomial.T (if b then 1 else -1) := by
  have h := Spec.preimage_comp (chartIso K).hom ((F K b).fromAffineOpen (overlapAffine K) hb)
  rw [chartIso_fac K b hb, Spec.preimage_map] at h
  change ((Spec.preimage ((F K b).fromAffineOpen (overlapAffine K) hb)) ≫
      Spec.preimage (chartIso K).hom) Polynomial.X = _
  rw [← h]
  change (Polynomial.aeval (if b then LaurentPolynomial.T 1 else LaurentPolynomial.T (-1)) :
    Polynomial K →ₐ[K] LaurentPolynomial K) Polynomial.X = _
  rw [Polynomial.aeval_X]
  cases b <;> rfl

private def coordinate (b : Bool) (hb : W K ≤ (F K b).originalOpen) : Γ(X K, W K) :=
  (Spec.preimage ((F K b).fromAffineOpen (overlapAffine K) hb)) Polynomial.X

private theorem frame_coefficient (b : Bool) (hb : W K ≤ (F K b).originalOpen) :
    (F K b).overlapDifferentialCoefficient (overlapAffine K) hb (coordinate K b hb) = 1 := by
  let := (F K b).ground
  let := actualAffineMapAlgebra ((F K b).fromAffineOpen (overlapAffine K) hb)
  let a : (F K b).ring := Polynomial.X
  change (F K b).overlapDifferentialCoefficient (overlapAffine K) hb
    (algebraMap (F K b).ring Γ(X K, W K) a) = 1
  rw [ActualRelativeCanonicalModuleFrame.overlapDifferentialCoefficient_algebraMap]
  have h : (F K b).line.fundamental (KaehlerDifferential.D K (F K b).ring a) = (F K b).frame 1 :=
    (actualProjectiveLineCotangentChart_frame_one K b).symm
  rw [h, LinearEquiv.symm_apply_apply, map_one]

set_option maxRecDepth 3200 in
set_option maxHeartbeats 2300000 in
-- Use the same two original polynomial charts and their actual Laurent restriction maps.
/-- The transition from the infinity-chart differential to the other
original differential is multiplication by the negative square of the Laurent coordinate. -/
theorem actualProjectiveLineCanonicalLaurentTransition :
    ρ K ((F K true).transition (F K false) (overlapAffine K) inf_le_left inf_le_right :
      Γ(X K, W K)) = -((LaurentPolynomial.T 1 : LaurentPolynomial K) ^ 2) := by
  let x := coordinate K true inf_le_left
  let y := coordinate K false inf_le_right
  have hx : ρ K x = LaurentPolynomial.T 1 :=
    actualProjectiveLineCanonicalLaurentReadout_coordinate K true inf_le_left
  have hy : ρ K y = LaurentPolynomial.T (-1) :=
    actualProjectiveLineCanonicalLaurentReadout_coordinate K false inf_le_right
  have hxy : x * y = 1 := by
    apply actualProjectiveLineCanonicalLaurentReadout_injective K
    rw [map_mul, hx, hy, ← LaurentPolynomial.T_add, show 1 + (-1 : ℤ) = 0 from rfl,
      LaurentPolynomial.T_zero, map_one]
  let u : Γ(X K, W K)ˣ := ⟨y, x, (mul_comm y x).trans hxy, hxy⟩
  have hInv := (F K false).overlapDifferentialCoefficient_inv (overlapAffine K) inf_le_right u
  change (F K false).overlapDifferentialCoefficient (overlapAffine K) inf_le_right x =
    -x ^ 2 * (F K false).overlapDifferentialCoefficient (overlapAffine K) inf_le_right y at hInv
  rw [frame_coefficient K false, mul_one] at hInv
  have h := (F K true).overlapDifferentialCoefficient_change (F K false) (overlapAffine K)
    inf_le_left inf_le_right x
  rw [frame_coefficient K true, mul_one, hInv] at h
  rw [← h, map_neg, map_pow, hx]

end WP.AlgebraicGeometry.MarkedCurves
