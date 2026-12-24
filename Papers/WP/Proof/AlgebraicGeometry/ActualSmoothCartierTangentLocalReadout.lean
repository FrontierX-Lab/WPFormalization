import Papers.WP.Proof.AlgebraicGeometry.ActualClosedIdealAffineSections
import Papers.WP.Proof.AlgebraicGeometry.ActualSmoothCanonicalAffineRestriction
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineDivisorTangentRestriction
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineHomSectionEvaluation

/-! An ideal-valued derivation on an original smooth Cartier affine chart
acts on the sections of the original logarithmic sheaf. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.Geometry.SectionConormal WP.Geometry.ModuleHomSheaf
open scoped AlgebraicGeometry

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [IsAlgClosed K] {X Y : Scheme.{0}} [X.IsSeparated]
  {q : X ⟶ Spec (CommRingCat.of K)} [SmoothOfRelativeDimension 1 q]
  (δ : Y ⟶ X) [QuasiCompact δ] [(ideal δ).IsQuasicoherent]
  (F : ∀ x : X, ActualRelativeCanonicalModuleFrame q x)
  (U : X.affineOpens) {x : X} (hx : U.val ≤ (F x).originalOpen)

private abbrev A := Γ(X, U.val)
private abbrev J := δ.ker.ideal U
private abbrev M := actualCanonicalModuleAtlasLine F
private abbrev L := homSheaf X (ideal δ) (M F)
private abbrev B := A U ⧸ J δ U
private abbrev ground := actualAffineMapAlgebra (U.property.fromSpec ≫ q)

private abbrev π :
    let := ground (q := q) U
    A U →ₐ[K] B δ U :=
  let := ground (q := q) U
  Ideal.Quotient.mkₐ K (J δ U)

private def idealKernelEquiv :
    let := ground (q := q) U
    J δ U ≃ₗ[A U] RingHom.ker (π (q := q) δ U).toRingHom :=
  let := ground (q := q) U
  LinearEquiv.ofEq _ _ (Ideal.mk_ker (I := J δ U)).symm

set_option maxHeartbeats 1600000 in
-- The ideal and differential comparisons are taken in the same actual affine ring.
/-- The actual logarithmic sections are exactly the linear maps from the
original Cartier ideal to the original smooth differential module. -/
def actualSmoothCartierAffineHomEquiv :
    let := ground (q := q) U
    Γ(L δ F, U.val) ≃ₗ[A U]
      ((RingHom.ker (π (q := q) δ U).toRingHom) →ₗ[A U] Ω[A U⁄K]) :=
  let := ground (q := q) U
  let eI := actualClosedIdealAffineSectionsEquiv δ U ≪≫ₗ idealKernelEquiv (q := q) δ U
  let eM := actualSmoothCanonicalAffineSectionEquiv F U.property hx
  (actualAffineHomSectionEquiv (ideal δ) (M F) U.property) ≪≫ₗ LinearEquiv.arrowCongr eI eM

omit [IsAlgClosed K] [X.IsSeparated] [SmoothOfRelativeDimension 1 q] [QuasiCompact δ]
  [(ideal δ).IsQuasicoherent] in
private theorem divisor_derivation_evaluation
    (d : let := ground (q := q) U
      Derivation K (A U) (A U))
    (hd : ∀ a, d a ∈ J δ U) :
    let := ground (q := q) U
    ∀ (p : B δ U →ₐ[K] K) (a : A U), p (π (q := q) δ U (d a)) = 0 := by
  let := ground (q := q) U
  change ∀ (p : B δ U →ₐ[K] K) (a : A U), p (π (q := q) δ U (d a)) = 0
  intro p a
  change p (Ideal.Quotient.mk (J δ U) (d a)) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hd a), map_zero]

variable [_root_.IsReduced (B δ U)]
  (hFinite : let := ground (q := q) U
    Algebra.FiniteType K (B δ U))
  (d : let := ground (q := q) U
    Derivation K (A U) (A U))
  (hd : ∀ a, d a ∈ J δ U) (c : A U ≃ₗ[A U] J δ U)

set_option maxHeartbeats 1500000 in
-- The coefficient is computed using the original Cartier generator.
/-- The actual logarithmic tangent functional evaluated in the original
smooth Cartier affine chart. -/
def actualSmoothCartierTangentLocalReadout :
    Γ(L δ F, U.val) →ₗ[A U] Γ(unit X, U.val) :=
  let := ground (q := q) U
  let := hFinite
  let w := c ≪≫ₗ idealKernelEquiv (q := q) δ U
  let φ := actualAffineDivisorTangentFunctional (π (q := q) δ U) d
    (divisor_derivation_evaluation (q := q) δ U d hd) w
  φ.comp (actualSmoothCartierAffineHomEquiv δ F U hx).toLinearMap

set_option maxHeartbeats 1500000 in
-- Use the original affine coefficient equivalence to detect vanishing.
/-- If the actual affine logarithmic functional vanishes then the
original affine derivation vanishes. -/
theorem actualSmoothCartierTangentLocalReadout_eq_zero_iff :
    let := ground (q := q) U
    actualSmoothCartierTangentLocalReadout δ F U hx hFinite d hd c = 0 ↔ d = 0 := by
  let := ground (q := q) U
  let := hFinite
  let w := c ≪≫ₗ idealKernelEquiv (q := q) δ U
  let e := actualSmoothCartierAffineHomEquiv δ F U hx
  let φ := actualAffineDivisorTangentFunctional (π (q := q) δ U) d
    (divisor_derivation_evaluation (q := q) δ U d hd) w
  have hφ := actualAffineDivisorTangentFunctional_eq_zero_iff
    (π (q := q) δ U) d (divisor_derivation_evaluation (q := q) δ U d hd) w
  change φ.comp e.toLinearMap = 0 ↔ d = 0
  rw [← hφ]
  constructor
  · intro h
    ext z
    obtain ⟨y, rfl⟩ := e.surjective z
    exact DFunLike.congr_fun h y
  · intro h
    change φ = 0 at h
    rw [h, LinearMap.zero_comp]

section Restriction

variable {V : X.affineOpens} {y : X} (hy : V.val ≤ (F y).originalOpen)
  (h : V.val ≤ U.val) [_root_.IsReduced (B δ V)]
  (hFinite' : let := ground (q := q) V
    Algebra.FiniteType K (B δ V))
  (d' : let := ground (q := q) V
    Derivation K (A V) (A V))
  (hd' : ∀ a, d' a ∈ J δ V) (c' : A V ≃ₗ[A V] J δ V)

set_option maxHeartbeats 2800000 in
-- Restrict the original Hom sections and test on the same Cartier generator.
/-- The local logarithmic tangent functional commutes with restriction on
the original affine section modules. -/
theorem actualSmoothCartierTangentLocalReadout_restrict
    (hDer : ∀ a, openCoefficientRestriction h (d a) = d' (openCoefficientRestriction h a))
    (hReg : Function.Injective fun z : A V => z * openCoefficientRestriction h (c 1 : A U))
    (s : Γ(L δ F, U.val)) :
    actualSmoothCartierTangentLocalReadout δ F V hy hFinite' d' hd' c'
        (openModuleRestriction (L δ F) h s) =
      openModuleRestriction (unit X) h (actualSmoothCartierTangentLocalReadout
        δ F U hx hFinite d hd c s) := by
  let := ground (q := q) U
  let := ground (q := q) V
  let := hFinite
  let := hFinite'
  let : Algebra (A U) (A V) := (openCoefficientRestriction h).toAlgebra
  let := actualSmoothAffineRestrictionScalarTower (q := q) U.property V.property h
  let I := ideal δ
  let C := M F
  let eIU := actualClosedIdealAffineSectionsEquiv δ U ≪≫ₗ idealKernelEquiv (q := q) δ U
  let eIV := actualClosedIdealAffineSectionsEquiv δ V ≪≫ₗ idealKernelEquiv (q := q) δ V
  let eCV := actualSmoothCanonicalAffineSectionEquiv F V.property hy
  let G := actualSmoothCartierAffineHomEquiv δ F U hx
  let H := actualSmoothCartierAffineHomEquiv δ F V hy
  let w := c ≪≫ₗ idealKernelEquiv (q := q) δ U
  let w' := c' ≪≫ₗ idealKernelEquiv (q := q) δ V
  let a := eIU.symm (w 1)
  let a' := eIV (openModuleRestriction I h a)
  let s' := openModuleRestriction (L δ F) h s
  let hδ := divisor_derivation_evaluation (q := q) δ U d hd
  let hδ' := divisor_derivation_evaluation (q := q) δ V d' hd'
  have ha : (a' : A V) = algebraMap (A U) (A V) (w 1 : A U) := by
    have h₀ := actualClosedIdealAffineSectionsEquiv_restrict δ (U := U) (V := V) h a
    have h₁ : (eIU a : A U) = (w 1 : A U) := by
      rw [show eIU a = w 1 from eIU.apply_symm_apply _]
    change (a' : A V) = openCoefficientRestriction h (w 1 : A U)
    exact h₀.trans (congrArg (openCoefficientRestriction h) h₁)
  have hRight : (H s') a' = eCV
      (actualHomSectionEvaluation I C s' (openModuleRestriction I h a)) := by
    change eCV (actualAffineHomSectionEquiv I C V.property s' (eIV.symm a')) = _
    rw [show eIV.symm a' = openModuleRestriction I h a from eIV.symm_apply_apply _,
      actualAffineHomSectionEquiv_apply]
  have hLeft := actualSmoothCanonicalAffineSectionEquiv_restrict (q := q)
    U.property V.property h F hx hy (actualHomSectionEvaluation I C s a)
  have hHom : actualHomSectionEvaluation I C s' (openModuleRestriction I h a) =
      openModuleRestriction C h (actualHomSectionEvaluation I C s a) :=
    actualHomSectionEvaluation_restrict I C h s a
  have hT : actualAffineTangentDifferentialMap (K := K) ((G s) (w 1)) = (H s') a' := by
    rw [hRight, hHom]
    change actualAffineTangentDifferentialMap (K := K)
      (actualSmoothCanonicalAffineSectionEquiv F U.property hx
        (actualAffineHomSectionEquiv I C U.property s a)) = _
    rw [actualAffineHomSectionEquiv_apply]
    exact hLeft.symm
  have hRegular : Function.Injective fun z : A V => z * (a' : A V) := by
    rw [ha]
    exact hReg
  have hComp := actualAffineDivisorTangentFunctional_restrict
    (π (q := q) δ U) (π (q := q) δ V) d d' hδ hδ' hDer w w'
    (G s) (H s') a' ha hRegular hT
  exact hComp.symm

end Restriction

end WP.AlgebraicGeometry.MarkedCurves
