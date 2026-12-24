import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalFixedChartDerivative
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteProjectiveLineDualOverlap
import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalAtlasInverseDerivative
import Papers.WP.Proof.AlgebraicGeometry.ActualReducedFiniteAlgebraTraceExt
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Ideal

/-! The canonical comparison on either full original chart
localizes to the same actual Laurent overlap. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite LaurentPolynomial Polynomial TensorProduct
open scoped TensorProduct
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.AlgebraicGeometry.ProjectiveH1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : Scheme.{0}} (f : X ⟶ projectiveLine K)
  [X.IsSeparated] [IsFinite f] [Flat f] [CharZero K] [AlgebraicGeometry.IsReduced X]
  (F : ∀ x : X, ActualRelativeCanonicalModuleFrame (f ≫ lineStructureMorphism K) x)

private abbrev targetChart (i : Bool) := (linePolynomialChart K i).opensRange
private abbrev targetOverlap := (lineOverlap K).opensRange
private abbrev sourceChart (i : Bool) := f ⁻¹ᵁ targetChart (K := K) i
private abbrev sourceOverlap := f ⁻¹ᵁ targetOverlap (K := K)
private abbrev chartCoeff (i : Bool) := Γ(projectiveLine K, targetChart (K := K) i)
private abbrev overlapCoeff := Γ(projectiveLine K, targetOverlap (K := K))
private abbrev chartRing (i : Bool) := Γ(X, sourceChart f i)
private abbrev overlapRing := Γ(X, sourceOverlap f)
private abbrev ω := actualCanonicalModuleAtlasLine F

private abbrev chartAffine (i : Bool) : IsAffineOpen (sourceChart f i) :=
  (isAffineOpen_opensRange (linePolynomialChart K i)).preimage f
private abbrev overlapAffine : IsAffineOpen (sourceOverlap f) :=
  (isAffineOpen_opensRange (lineOverlap K)).preimage f

omit [CharZero K] in
private theorem overlap_le_chart (i : Bool) :
    targetOverlap (K := K) ≤ targetChart (K := K) i := by
  change (lineOverlap K).opensRange ≤ _
  rw [lineOverlap_range]
  cases i
  · exact inf_le_left
  · exact inf_le_right

private abbrev overlapSourceLE (i : Bool) :=
  f.preimage_mono (overlap_le_chart (K := K) i)

local instance canonicalLaurentChartAction (i : Bool) :
    Algebra (chartCoeff (K := K) i) (chartRing f i) :=
  (f.app (targetChart (K := K) i)).hom.toAlgebra
local instance canonicalLaurentOverlapAction : Algebra (overlapCoeff (K := K)) (overlapRing f) :=
  (f.app (targetOverlap (K := K))).hom.toAlgebra

private abbrev chartDual (i : Bool) := Module.Dual (chartCoeff (K := K) i) (chartRing f i)
private abbrev overlapDual := Module.Dual (overlapCoeff (K := K)) (overlapRing f)

local instance canonicalLaurentChartDualAction (i : Bool) :
    Module (chartRing f i) (chartDual f i) :=
  actualFiniteAlgebraDualModule
local instance canonicalLaurentOverlapDualAction : Module (overlapRing f) (overlapDual f) :=
  actualFiniteAlgebraDualModule

private abbrev coord (i : Bool) := actualLineChartCoefficient f i Polynomial.X

omit [X.IsSeparated] [IsFinite f] [Flat f] [CharZero K] [AlgebraicGeometry.IsReduced X] in
private theorem coord_basicOpen_eq (i : Bool) : X.basicOpen (coord f i) = sourceOverlap f := by
  change X.basicOpen (f.app (targetChart (K := K) i) (linePositivePowerChartCoordinate K i)) = _
  rw [← Scheme.preimage_basicOpen]
  rw [show (projectiveLine K).basicOpen (linePositivePowerChartCoordinate K i) =
    targetOverlap (K := K) by
      simpa using linePositivePowerChartCoordinate_basicOpen K i Nat.zero_lt_one]

private abbrev canonicalSourceRestriction (i : Bool) :=
  actualAffineModuleRestriction (ω f F) (sourceOverlap f) (overlapSourceLE f i)

set_option maxHeartbeats 1200000 in
-- Use the actual affine localization of the genuine original canonical module.
omit [Flat f] [CharZero K] [AlgebraicGeometry.IsReduced X] in
/-- The original canonical module on the literal Laurent overlap is
the true localization from either original affine chart. -/
private theorem canonicalSourceRestriction_baseChange (i : Bool) :
    letI := actualFiniteProjectiveLineDualOverlapAlgebra f i
    letI := Module.compHom Γ(ω f F, sourceOverlap f)
      (openCoefficientRestriction (overlapSourceLE f i))
    letI : IsScalarTower (chartRing f i) (overlapRing f) Γ(ω f F, sourceOverlap f) :=
      IsScalarTower.of_compHom _ _ _
    IsBaseChange (overlapRing f) (canonicalSourceRestriction f F i) := by
  let := actualFiniteProjectiveLineDualOverlapAlgebra f i
  let : Module (chartRing f i) Γ(ω f F, sourceOverlap f) :=
    Module.compHom _ (openCoefficientRestriction (overlapSourceLE f i))
  let : IsScalarTower (chartRing f i) (overlapRing f) Γ(ω f F, sourceOverlap f) :=
    IsScalarTower.of_compHom _ _ _
  let : (ω f F).IsLocallyFree := actualCanonicalModuleAtlasLine_locallyFree F
  let : (ω f F).IsQuasicoherent := inferInstance
  let a := coord f i
  let : IsLocalization.Away a (overlapRing f) :=
    (chartAffine f i).isLocalization_of_eq_basicOpen a (homOfLE (overlapSourceLE f i))
      (coord_basicOpen_eq f i).symm
  have h {W : X.Opens} (hW : W = X.basicOpen a) (h : W ≤ sourceChart f i) :
      letI := Module.compHom Γ(ω f F, W) (openCoefficientRestriction h)
      IsLocalizedModule.Away a (actualAffineModuleRestriction (ω f F) W h) := by
    subst W
    exact actualAffineOpenModule_basicOpenLocalization (chartAffine f i) (ω f F) a
  let := h (coord_basicOpen_eq f i).symm (overlapSourceLE f i)
  exact IsLocalizedModule.isBaseChange (.powers a) (overlapRing f)
    (canonicalSourceRestriction f F i)

variable (i : Bool)
  (hC : ∀ x ∈ sourceChart f i, ∃ C : ActualProjectiveLineFixedChartMonicPresentation f i,
    f x ∈ C.val.openSet)

/-- The true finite-dual comparison on the same original Laurent overlap
obtained by localizing either fixed original chart comparison. -/
def actualCanonicalFiniteDualLaurentOverlapEquiv :
    Γ(ω f F, sourceOverlap f) ≃ₗ[overlapRing f] overlapDual f := by
  let := actualFiniteProjectiveLineDualOverlapAlgebra f i
  let : Module (chartRing f i) Γ(ω f F, sourceOverlap f) :=
    Module.compHom _ (openCoefficientRestriction (overlapSourceLE f i))
  let : IsScalarTower (chartRing f i) (overlapRing f) Γ(ω f F, sourceOverlap f) :=
    IsScalarTower.of_compHom _ _ _
  let e := actualCanonicalFiniteDualChartSectionsEquiv f F i hC
  exact ((canonicalSourceRestriction_baseChange f F i).equiv.symm.trans
    (AlgebraTensorModule.congr (LinearEquiv.refl (overlapRing f) (overlapRing f)) e)).trans
      (actualFiniteProjectiveLineDualOverlapEquiv f i)

/-- The overlap comparison on an actual restricted canonical section
is the literal original source tensor of the whole-chart comparison. -/
theorem actualCanonicalFiniteDualLaurentOverlapEquiv_restrict
    (s : Γ(ω f F, sourceChart f i)) :
    letI := actualFiniteProjectiveLineDualOverlapAlgebra f i
    actualCanonicalFiniteDualLaurentOverlapEquiv f F i hC
      (openModuleRestriction (ω f F) (overlapSourceLE f i) s) =
        actualFiniteProjectiveLineDualOverlapEquiv f i
          ((1 : overlapRing f) ⊗ₜ[chartRing f i]
            actualCanonicalFiniteDualChartSectionsEquiv f F i hC s) := by
  let := actualFiniteProjectiveLineDualOverlapAlgebra f i
  let : Module (chartRing f i) Γ(ω f F, sourceOverlap f) :=
    Module.compHom _ (openCoefficientRestriction (overlapSourceLE f i))
  let : IsScalarTower (chartRing f i) (overlapRing f) Γ(ω f F, sourceOverlap f) :=
    IsScalarTower.of_compHom _ _ _
  let e := (canonicalSourceRestriction_baseChange f F i).equiv
  let d := actualCanonicalFiniteDualChartSectionsEquiv f F i hC
  have h : e ((1 : overlapRing f) ⊗ₜ[chartRing f i] s) =
      openModuleRestriction (ω f F) (overlapSourceLE f i) s := by
    change (1 : overlapRing f) • openModuleRestriction (ω f F) (overlapSourceLE f i) s = _
    exact one_smul _ _
  change actualFiniteProjectiveLineDualOverlapEquiv f i
      (AlgebraTensorModule.congr (LinearEquiv.refl (overlapRing f) (overlapRing f)) d
        (e.symm (openModuleRestriction (ω f F) (overlapSourceLE f i) s))) = _
  rw [← h, LinearEquiv.symm_apply_apply, AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply]

/-- The localized comparison takes the original chart coordinate
derivative on the full Laurent overlap to the genuine negative trace. -/
theorem actualCanonicalFiniteDualLaurentOverlapEquiv_derivative :
    actualCanonicalFiniteDualLaurentOverlapEquiv f F i hC
      (actualCanonicalAtlasSectionDerivative F (overlapAffine f)
        ((X.presheaf.map (homOfLE (overlapSourceLE f i)).op) (coord f i))) =
      -Algebra.trace (overlapCoeff (K := K)) (overlapRing f) := by
  let := actualFiniteProjectiveLineDualOverlapAlgebra f i
  rw [← actualCanonicalAtlasSectionDerivative_restrict_affine F (chartAffine f i) (overlapAffine f)
    (overlapSourceLE f i), actualCanonicalFiniteDualLaurentOverlapEquiv_restrict,
    actualCanonicalFiniteDualChartSectionsEquiv_derivative, TensorProduct.tmul_neg, map_neg,
    actualFiniteProjectiveLineDualOverlapEquiv_trace]

omit [X.IsSeparated] [IsFinite f] [Flat f] [CharZero K] [AlgebraicGeometry.IsReduced X] in
private theorem restrictCoordinate (j : Bool) :
    (X.presheaf.map (homOfLE (overlapSourceLE f j)).op) (coord f j) =
      actualLineOverlapCoefficient f (T (if j then 1 else -1)) := by
  let e := (affineImageSectionsIso (linePolynomialChart K j)).commRingCatIsoToRingEquiv
  let d := (affineImageSectionsIso (lineOverlap K)).commRingCatIsoToRingEquiv
  let h := overlap_le_chart (K := K) j
  let s := (projectiveLine K).presheaf.map (homOfLE h).op
  have he := ConcreteCategory.congr_hom (lineOverlap_sections K j h)
    (e.symm (Polynomial.X : K[X]))
  change d (s (e.symm Polynomial.X)) =
    lineLaurentPolynomial K j (e (e.symm Polynomial.X)) at he
  rw [RingEquiv.apply_symm_apply] at he
  have hX : lineLaurentPolynomial K j (Polynomial.X : K[X]) = T (if j then 1 else -1) := by
    cases j
    · rw [lineLaurent_negative, RingHom.comp_apply, lineLaurent_positive]
      simp
    · rw [lineLaurent_positive]
      simp
  have hs : s (e.symm Polynomial.X) = d.symm (T (if j then 1 else -1)) := by
    apply d.injective
    rw [RingEquiv.apply_symm_apply]
    exact he.trans hX
  have hn := (ConcreteCategory.congr_hom (f.naturality (homOfLE h).op)
    (e.symm (Polynomial.X : K[X]))).symm
  change (X.presheaf.map (homOfLE (overlapSourceLE f j)).op)
      (f.app (targetChart (K := K) j) (e.symm Polynomial.X)) =
      f.app (targetOverlap (K := K)) (s (e.symm Polynomial.X)) at hn
  rw [hs] at hn
  exact hn

omit [Flat f] [CharZero K] [AlgebraicGeometry.IsReduced X] in
private theorem overlap_derivative_relation :
    actualCanonicalAtlasSectionDerivative F (overlapAffine f)
      ((X.presheaf.map (homOfLE (overlapSourceLE f false)).op) (coord f false)) =
    -(actualLineOverlapCoefficient f (T (-2))) •
      actualCanonicalAtlasSectionDerivative F (overlapAffine f)
        ((X.presheaf.map (homOfLE (overlapSourceLE f true)).op) (coord f true)) := by
  rw [restrictCoordinate, restrictCoordinate]
  let c := actualLineOverlapCoefficient f
  have h : c (T (-1)) * c (T 1) = 1 := by
    rw [← map_mul, ← T_add, neg_add_cancel, T_zero, map_one]
  have hd := actualCanonicalAtlasSectionDerivative_of_mul_eq_one F (overlapAffine f) h
  change actualCanonicalAtlasSectionDerivative F (overlapAffine f) (c (T (-1))) =
    -(c (T (-2))) • actualCanonicalAtlasSectionDerivative F (overlapAffine f) (c (T 1))
  rw [hd, ← map_pow, T_pow]
  rfl

private theorem actualLaurentRing_principal (K : Type) [Field K] :
    IsPrincipalIdealRing (LaurentPolynomial K) := by
  constructor
  intro J
  have hJ : (J.under K[X]).IsPrincipal := inferInstance
  obtain ⟨a, h⟩ := hJ
  refine ⟨algebraMap K[X] (LaurentPolynomial K) a, ?_⟩
  have hMap := IsLocalization.map_under (Submonoid.powers (Polynomial.X : K[X]))
    (LaurentPolynomial K) J
  rw [h, Ideal.map_span, Set.image_singleton] at hMap
  exact hMap.symm

set_option maxHeartbeats 1150000 in
-- The Laurent coefficient ring is the genuine original localization of the PID.
omit [X.IsSeparated] [CharZero K] [AlgebraicGeometry.IsReduced X] in
private theorem actualLaurentOverlapFiniteFree :
    Module.Finite (overlapCoeff (K := K)) (overlapRing f) ∧
      Module.Free (overlapCoeff (K := K)) (overlapRing f) := by
  let e := (affineImageSectionsIso (lineOverlap K)).commRingCatIsoToRingEquiv
  let : IsDomain (overlapCoeff (K := K)) := MulEquiv.isDomain (LaurentPolynomial K) e.toMulEquiv
  let : IsPrincipalIdealRing (LaurentPolynomial K) := actualLaurentRing_principal K
  let : IsPrincipalIdealRing (overlapCoeff (K := K)) :=
    IsPrincipalIdealRing.of_surjective e.symm e.symm.surjective
  let hW := isAffineOpen_opensRange (lineOverlap K)
  let : Module.Finite (overlapCoeff (K := K)) (overlapRing f) :=
    f.finite_app _ hW
  let : Module.Flat (overlapCoeff (K := K)) (overlapRing f) := by
    change (f.app (targetOverlap (K := K))).hom.Flat
    rw [f.app_eq_appLE]
    exact HasRingHomProperty.appLE @Flat f inferInstance ⟨targetOverlap, hW⟩
      ⟨sourceOverlap f, overlapAffine f⟩ le_rfl
  exact ⟨inferInstance, inferInstance⟩

set_option maxRecDepth 4300 in
set_option maxHeartbeats 2100000 in
-- Reduce the equality of the original maps to the genuine finite trace on the actual Laurent ring.
/-- The two genuine whole-chart comparisons have exactly the inverse
line cotangent transition on their entire actual common Laurent overlap. -/
theorem actualCanonicalFiniteDualLaurentOverlapEquiv_coordinateChange
    (hFalse : ∀ x ∈ sourceChart f false,
      ∃ C : ActualProjectiveLineFixedChartMonicPresentation f false, f x ∈ C.val.openSet)
    (hTrue : ∀ x ∈ sourceChart f true,
      ∃ C : ActualProjectiveLineFixedChartMonicPresentation f true, f x ∈ C.val.openSet) :
    (actualCanonicalFiniteDualLaurentOverlapEquiv f F true hTrue).toLinearMap =
      -(actualLineOverlapCoefficient f (T (-2))) •
        (actualCanonicalFiniteDualLaurentOverlapEquiv f F false hFalse).toLinearMap := by
  let A := overlapCoeff (K := K)
  let B := overlapRing f
  let e := (affineImageSectionsIso (lineOverlap K)).commRingCatIsoToRingEquiv
  let : IsDomain A := MulEquiv.isDomain (LaurentPolynomial K) e.toMulEquiv
  let : CharZero A := ⟨fun m n h => by
    have hcast (r : ℕ) : (e (r : A)).coeff 0 = (r : K) := by
      rw [map_natCast, ← map_natCast (LaurentPolynomial.C : K →+* LaurentPolynomial K) r,
        ← LaurentPolynomial.single_eq_C]
      simp
    exact Nat.cast_injective (R := K)
      ((hcast m).symm.trans ((congrArg (fun z : A => (e z).coeff 0) h).trans (hcast n)))⟩
  let : Module.Finite A B := (actualLaurentOverlapFiniteFree f).1
  let : Module.Free A B := (actualLaurentOverlapFiniteFree f).2
  let : IsScalarTower A B (overlapDual f) := by
    apply IsScalarTower.of_algebraMap_smul
    intro a l
    apply LinearMap.ext
    intro b
    rw [actualFiniteAlgebraDualModule_smul_apply]
    change l (algebraMap A B a * b) = a • l b
    rw [← Algebra.smul_def, map_smul]
  let p := actualCanonicalFiniteDualLaurentOverlapEquiv f F true hTrue
  let q := actualCanonicalFiniteDualLaurentOverlapEquiv f F false hFalse
  let s := -(actualLineOverlapCoefficient f (T (-2)))
  let d (j : Bool) := actualCanonicalAtlasSectionDerivative F (overlapAffine f)
    ((X.presheaf.map (homOfLE (overlapSourceLE f j)).op) (coord f j))
  let tr := Algebra.trace A B
  have hP : p (d true) = -tr :=
    actualCanonicalFiniteDualLaurentOverlapEquiv_derivative f F true hTrue
  have hQ : q (d false) = -tr :=
    actualCanonicalFiniteDualLaurentOverlapEquiv_derivative f F false hFalse
  have hD : d false = s • d true := overlap_derivative_relation f F
  have h : p (d false) = (s • q.toLinearMap) (d false) := by
    change p (d false) = s • q (d false)
    rw [hQ, hD, map_smul, hP]
  let p' := p.toLinearMap.comp q.symm.toLinearMap
  let q' := (s • q.toLinearMap).comp q.symm.toLinearMap
  have ht : p' (-tr) = q' (-tr) := by
    change p (q.symm (-tr)) = (s • q.toLinearMap) (q.symm (-tr))
    rw [← hQ, LinearEquiv.symm_apply_apply]
    exact h
  rw [map_neg, map_neg] at ht
  have hpq := actualReducedFiniteFreeAlgebra_trace_ext A B (overlapDual f) p' q'
    (neg_injective ht)
  apply LinearMap.ext
  intro x
  have hx := DFunLike.congr_fun hpq (q x)
  change p (q.symm (q x)) = (s • q.toLinearMap) (q.symm (q x)) at hx
  change p x = (s • q.toLinearMap) x
  simpa only [LinearEquiv.symm_apply_apply] using hx

end WP.AlgebraicGeometry.MarkedCurves
