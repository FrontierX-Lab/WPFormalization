import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteLaurentSectionDifference
import Papers.WP.Proof.AlgebraicGeometry.ActualProjectiveLinePositivePowerBasicOpens
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineFramedModuleFinite
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineOpenModuleLocalization
import Papers.WP.Proof.AlgebraicGeometry.ActualLaurentModuleFiniteDifferenceQuotient
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineModuleCechNativeH1
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalCurveFiniteProjectiveLineMap
import Papers.WP.Proof.AlgebraicGeometry.ActualTwoOpenCechQuotientComparison
import Mathlib.Algebra.Module.LocalizedModule.Away
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-! Sections on the actual two affine inverse-image charts of a finite map to
the projective line have eventual surjective twisted Čech differences. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Polynomial LaurentPolynomial
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents

open WP.AlgebraicGeometry.MarkedCurves WP.AlgebraicGeometry.AffineH1
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.ProjectiveH1

variable {K : Type} [Field K] {X : Scheme.{0}}

private abbrev O (K : Type) [Field K] (i : Bool) := (linePolynomialChart K i).opensRange
private abbrev W (K : Type) [Field K] := (lineOverlap K).opensRange
private theorem hW (i : Bool) : W K ≤ O K i := by
  change (lineOverlap K).opensRange ≤ O K i
  rw [lineOverlap_range]
  cases i
  · exact inf_le_left
  · exact inf_le_right

private abbrev restrict {Y : Scheme.{0}} {U V : Y.Opens} (h : V ≤ U) :
    Γ(Y, U) →+* Γ(Y, V) := (Y.presheaf.map (homOfLE h).op).hom

private abbrev sourceRes (f : X ⟶ projectiveLine K) (i : Bool) :=
  restrict (f.preimage_mono (hW (K := K) i))

private abbrev chartEval (K : Type) [Field K] (i : Bool) :=
  (affineImageSectionsIso (linePolynomialChart K i)).commRingCatIsoToRingEquiv

private abbrev overlapEval (K : Type) [Field K] :=
  (affineImageSectionsIso (lineOverlap K)).commRingCatIsoToRingEquiv

private def overlapMap (f : X ⟶ projectiveLine K) :
    LaurentPolynomial K →+* Γ(X, f ⁻¹ᵁ W K) :=
  (f.app (W K)).hom.comp (overlapEval K).symm.toRingHom

private theorem chartMap_restrict (f : X ⟶ projectiveLine K) (i : Bool) (a : Polynomial K) :
    sourceRes f i (f.app (O K i) ((chartEval K i).symm a)) =
      overlapMap f (lineLaurentPolynomial K i a) := by
  have h := ConcreteCategory.congr_hom (lineOverlap_sections K i (hW i))
    ((chartEval K i).symm a)
  change overlapEval K (restrict (hW i) ((chartEval K i).symm a)) =
    lineLaurentPolynomial K i ((chartEval K i) ((chartEval K i).symm a)) at h
  rw [RingEquiv.apply_symm_apply] at h
  have hnat := (ConcreteCategory.congr_hom (f.naturality (homOfLE (hW i)).op)
    ((chartEval K i).symm a)).symm
  change sourceRes f i (f.app (O K i) ((chartEval K i).symm a)) =
    f.app (W K) (restrict (hW i) ((chartEval K i).symm a)) at hnat
  rw [hnat, overlapMap, RingHom.comp_apply]
  change f.app (W K) (restrict (hW i) ((chartEval K i).symm a)) =
    f.app (W K) ((overlapEval K).symm (lineLaurentPolynomial K i a))
  rw [← h, RingEquiv.symm_apply_apply]

private theorem lineLaurent_constant (i : Bool) (k : K) :
    lineLaurentPolynomial K i (Polynomial.C k) = LaurentPolynomial.C k := by
  cases i
  · rw [lineLaurent_negative, RingHom.comp_apply, lineLaurent_positive]
    simp
  · rw [lineLaurent_positive]
    simp

private theorem lineLaurent_coordinate (i : Bool) :
    lineLaurentPolynomial K i (Polynomial.X : Polynomial K) = T (if i then 1 else -1) := by
  cases i
  · rw [lineLaurent_negative, RingHom.comp_apply, lineLaurent_positive]
    simp
  · rw [lineLaurent_positive]
    simp

private theorem overlap_finite (f : X ⟶ projectiveLine K) [IsFinite f] :
    (overlapMap f).Finite :=
  RingHom.Finite.comp (f.finite_app (W K) (isAffineOpen_opensRange (lineOverlap K)))
    (RingHom.Finite.of_surjective _ (overlapEval K).symm.surjective)

private theorem overlap_clears (f : X ⟶ projectiveLine K) [IsFinite f] (i : Bool)
    (z : Γ(X, f ⁻¹ᵁ W K)) :
    ∃ m : ℕ, overlapMap f (T (if i then (m : ℤ) else -(m : ℤ))) * z ∈
      Set.range (sourceRes f i) := by
  let c := f.app (O K i) (linePositivePowerChartCoordinate K i)
  have hc : X.basicOpen c = f ⁻¹ᵁ W K := by
    change X.basicOpen (f.app (O K i) (linePositivePowerChartCoordinate K i)) = _
    rw [← Scheme.preimage_basicOpen]
    rw [show (projectiveLine K).basicOpen (linePositivePowerChartCoordinate K i) = W K by
      simpa using linePositivePowerChartCoordinate_basicOpen K i Nat.zero_lt_one]
  have hU : IsAffineOpen (f ⁻¹ᵁ O K i) :=
    (isAffineOpen_opensRange (linePolynomialChart K i)).preimage f
  let : Algebra Γ(X, f ⁻¹ᵁ O K i) Γ(X, f ⁻¹ᵁ W K) := (sourceRes f i).toAlgebra
  let : IsLocalization.Away c Γ(X, f ⁻¹ᵁ W K) :=
    hU.isLocalization_of_eq_basicOpen c (homOfLE (f.preimage_mono (hW i))) hc.symm
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (Submonoid.powers c) z
  obtain ⟨m, hm⟩ := b.property
  change z * sourceRes f i b.val = sourceRes f i a at hab
  rw [← hm, map_pow, mul_comm] at hab
  have hr : sourceRes f i c = overlapMap f (T (if i then 1 else -1)) := by
    unfold c linePositivePowerChartCoordinate
    rw [chartMap_restrict, lineLaurent_coordinate]
  have hrPower : (sourceRes f i c) ^ m = overlapMap f (T (if i then (m : ℤ) else -(m : ℤ))) := by
    rw [hr, ← map_pow, T_pow]
    cases i <;> simp
  rw [hrPower] at hab
  exact ⟨m, a, hab.symm⟩

/-- The actual coordinate section difference is onto for all sufficiently
positive degrees, on the original finite inverse image of the projective line. -/
theorem exists_actualFiniteProjectiveLine_sectionDifference
    (f : X ⟶ projectiveLine K) [IsFinite f] :
    ∃ bound : ℕ, ∀ d ≥ bound, ∀ z : Γ(X, f ⁻¹ᵁ (lineOverlap K).opensRange),
      ∃ a : Γ(X, f ⁻¹ᵁ (linePolynomialChart K false).opensRange),
      ∃ b : Γ(X, f ⁻¹ᵁ (linePolynomialChart K true).opensRange),
        sourceRes f true b - f.app (W K) (linePositivePowerTransition K d) *
          sourceRes f false a = z := by
  have hCoordinates (i : Bool) :
      overlapMap f (T (if i then 1 else -1)) ∈ Set.range (sourceRes f i) :=
    ⟨f.app (O K i) ((chartEval K i).symm Polynomial.X),
      (chartMap_restrict f i Polynomial.X).trans
        (congrArg (overlapMap f) (lineLaurent_coordinate i))⟩
  have hConstants (i : Bool) (k : K) :
      overlapMap f (LaurentPolynomial.C k) ∈ Set.range (sourceRes f i) :=
    ⟨f.app (O K i) ((chartEval K i).symm (Polynomial.C k)),
      (chartMap_restrict f i (Polynomial.C k)).trans
        (congrArg (overlapMap f) (lineLaurent_constant i k))⟩
  exact exists_actualFiniteLaurentSectionDifference (overlapMap f) (overlap_finite f)
    (sourceRes f false) (sourceRes f true) (hConstants false) (hConstants true)
    (hCoordinates false) (hCoordinates true) (overlap_clears f false) (overlap_clears f true)

private abbrev chartModule (f : X ⟶ projectiveLine K) (M : X.Modules) (i : Bool) :=
  Γ(M, f ⁻¹ᵁ O K i)

private abbrev overlapModule (f : X ⟶ projectiveLine K) (M : X.Modules) :=
  Γ(M, f ⁻¹ᵁ W K)

private abbrev chartCoefficient (f : X ⟶ projectiveLine K) (i : Bool) :
    Polynomial K →+* Γ(X, f ⁻¹ᵁ O K i) :=
  (f.app (O K i)).hom.comp (chartEval K i).symm.toRingHom

private abbrev moduleRes (f : X ⟶ projectiveLine K) (M : X.Modules) (i : Bool) :=
  openModuleRestriction M (f.preimage_mono (hW (K := K) i))

private theorem moduleRes_smul (f : X ⟶ projectiveLine K) (M : X.Modules) (i : Bool)
    (a : Polynomial K) (x : chartModule f M i) :
    moduleRes f M i (chartCoefficient f i a • x) =
      overlapMap f (lineLaurentPolynomial K i a) • moduleRes f M i x := by
  rw [map_smulₛₗ]
  change sourceRes f i (chartCoefficient f i a) • moduleRes f M i x = _
  rw [show sourceRes f i (chartCoefficient f i a) =
    overlapMap f (lineLaurentPolynomial K i a) from chartMap_restrict f i a]

private abbrev chartGroundModule (f : X ⟶ projectiveLine K) (M : X.Modules) (i : Bool) :
    Module K (chartModule f M i) :=
  Module.compHom _ ((chartCoefficient f i).comp Polynomial.C)

private abbrev overlapGroundModule (f : X ⟶ projectiveLine K) (M : X.Modules) :
    Module K (overlapModule f M) :=
  Module.compHom _ ((overlapMap f).comp LaurentPolynomial.C)

private abbrev overlapLaurentModule (f : X ⟶ projectiveLine K) (M : X.Modules) :
    Module (LaurentPolynomial K) (overlapModule f M) :=
  Module.compHom _ (overlapMap f)

private def moduleResGround (f : X ⟶ projectiveLine K) (M : X.Modules) (i : Bool) :
    letI := chartGroundModule f M i
    letI := overlapGroundModule f M
    chartModule f M i →ₗ[K] overlapModule f M := by
  let : Module K (chartModule f M i) := chartGroundModule f M i
  let : Module K (overlapModule f M) := overlapGroundModule f M
  exact ⟨(moduleRes f M i).toAddHom, fun k x => by
    change moduleRes f M i (chartCoefficient f i (Polynomial.C k) • x) =
      overlapMap f (LaurentPolynomial.C k) • moduleRes f M i x
    rw [moduleRes_smul, lineLaurent_constant]⟩

private theorem overlapModule_clears (f : X ⟶ projectiveLine K) [IsFinite f]
    (M : X.Modules) [M.IsQuasicoherent] (i : Bool) (z : overlapModule f M) :
    ∃ n : ℕ, overlapMap f (T (if i then (n : ℤ) else -(n : ℤ))) • z ∈
      Set.range (moduleRes f M i) := by
  let c := chartCoefficient f i (Polynomial.X : Polynomial K)
  have hc : X.basicOpen c = f ⁻¹ᵁ W K := by
    change X.basicOpen (f.app (O K i) (linePositivePowerChartCoordinate K i)) = _
    rw [← Scheme.preimage_basicOpen]
    rw [show (projectiveLine K).basicOpen (linePositivePowerChartCoordinate K i) = W K by
      simpa using linePositivePowerChartCoordinate_basicOpen K i Nat.zero_lt_one]
  have hU : IsAffineOpen (f ⁻¹ᵁ O K i) :=
    (isAffineOpen_opensRange (linePolynomialChart K i)).preimage f
  have H (D : X.Opens) (u : D = X.basicOpen c) (h : D ≤ f ⁻¹ᵁ O K i) :
      letI := Module.compHom Γ(M, D) (openCoefficientRestriction h)
      IsLocalizedModule.Away c (actualAffineModuleRestriction M D h) := by
    subst D
    exact actualAffineOpenModule_basicOpenLocalization hU M c
  have hLoc := H _ hc.symm (f.preimage_mono (hW i))
  let : Module Γ(X, f ⁻¹ᵁ O K i) (overlapModule f M) :=
    Module.compHom _ (sourceRes f i)
  let := hLoc
  obtain ⟨n, x, hx⟩ := IsLocalizedModule.Away.surj
    (actualAffineModuleRestriction M (f ⁻¹ᵁ W K) (f.preimage_mono (hW i))) c z
  change (sourceRes f i (c ^ n)) • z = moduleRes f M i x at hx
  have hp : (sourceRes f i c) ^ n = overlapMap f (T (if i then (n : ℤ) else -(n : ℤ))) := by
    rw [show sourceRes f i c = overlapMap f (T (if i then 1 else -1)) from
      (chartMap_restrict f i Polynomial.X).trans
        (congrArg (overlapMap f) (lineLaurent_coordinate i))]
    rw [← map_pow, T_pow]
    cases i <;> simp
  rw [map_pow, hp] at hx
  exact ⟨n, x, hx.symm⟩

/-- A genuine Laurent-linear functional of the original module overlap
is determined by its values on either original affine chart. -/
theorem actualFiniteProjectiveLine_laurentFunctional_ext_on_originalChart
    (f : X ⟶ projectiveLine K) [IsFinite f] (M : X.Modules) [M.IsQuasicoherent] (i : Bool)
    (l r : letI := overlapLaurentModule f M; overlapModule f M →ₗ[LaurentPolynomial K]
      LaurentPolynomial K)
    (h : ∀ z : chartModule f M i, l (moduleRes f M i z) = r (moduleRes f M i z)) : l = r := by
  let := overlapLaurentModule f M
  apply LinearMap.ext
  intro z
  obtain ⟨n, x, hx⟩ := overlapModule_clears f M i z
  let a : LaurentPolynomial K := T (if i then (n : ℤ) else -(n : ℤ))
  have ha : IsUnit a := LaurentPolynomial.isUnit_T _
  have hz : moduleRes f M i x = a • z := hx
  have hh := h x
  rw [hz, map_smul, map_smul] at hh
  exact ha.smul_left_cancel.mp hh

/-- Actual section restriction intertwines the actual polynomial and
Laurent scalar actions of the two original module-section rings. -/
theorem actualFiniteProjectiveLine_originalModuleRestriction_smul
    (f : X ⟶ projectiveLine K) (M : X.Modules) (i : Bool)
    (a : Polynomial K) (z : chartModule f M i) :
    moduleRes f M i (chartCoefficient f i a • z) =
      overlapMap f (lineLaurentPolynomial K i a) • moduleRes f M i z :=
  moduleRes_smul f M i a z

private theorem overlapFramedModule_finite (f : X ⟶ projectiveLine K) [IsFinite f]
    (M : X.Modules) [M.IsQuasicoherent] {ι : Type} (V : ι → X.Opens)
    (F : ∀ i, M.over (V i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (V i)))
    (hV : iSup V = ⊤) :
    letI := overlapLaurentModule f M
    Module.Finite (LaurentPolynomial K) (overlapModule f M) := by
  let A := Γ(projectiveLine K, W K)
  let B := overlapModule f M
  let : Algebra (LaurentPolynomial K) A := (overlapEval K).symm.toRingHom.toAlgebra
  let : Module A B := Module.compHom B (f.app (W K)).hom
  let : Module (LaurentPolynomial K) B := overlapLaurentModule f M
  let : IsScalarTower (LaurentPolynomial K) A B :=
    ⟨fun _ _ _ => by
      rw [Algebra.smul_def]
      exact mul_smul _ _ _⟩
  let : Module.Finite (LaurentPolynomial K) A := (overlapEval K).symm.finite
  let : Module.Finite A B := actualFiniteFramedModule_affineSections_finite f M V F hV _
    (isAffineOpen_opensRange (lineOverlap K))
  exact Module.Finite.trans A B

private theorem overlapScalarTower (f : X ⟶ projectiveLine K) (M : X.Modules) :
    letI := overlapGroundModule f M
    letI := overlapLaurentModule f M
    IsScalarTower K (LaurentPolynomial K) (overlapModule f M) := by
  let : Module K (overlapModule f M) := overlapGroundModule f M
  let : Module (LaurentPolynomial K) (overlapModule f M) := overlapLaurentModule f M
  change IsScalarTower K (LaurentPolynomial K) (overlapModule f M)
  constructor
  intro k t x
  change overlapMap f (k • t) • x =
    overlapMap f (LaurentPolynomial.C k) • (overlapMap f t • x)
  rw [Algebra.smul_def, ← LaurentPolynomial.C_eq_algebraMap, map_mul, mul_smul]

private abbrev framedLattice (f : X ⟶ projectiveLine K) (M : X.Modules) (i : Bool) :
    letI := overlapGroundModule f M
    Submodule K (overlapModule f M) :=
  letI := overlapGroundModule f M
  letI := chartGroundModule f M i
  LinearMap.range (moduleResGround f M i)

private theorem framedLattice_stable (f : X ⟶ projectiveLine K) (M : X.Modules) (i : Bool) :
    letI := overlapGroundModule f M
    letI := overlapLaurentModule f M
    ∀ y ∈ framedLattice f M i,
      (T (if i then 1 else -1) : LaurentPolynomial K) • y ∈ framedLattice f M i := by
  intro y hy
  obtain ⟨x, rfl⟩ : y ∈ Set.range (moduleRes f M i) := hy
  refine ⟨chartCoefficient f i Polynomial.X • x, ?_⟩
  change moduleRes f M i (chartCoefficient f i Polynomial.X • x) =
    overlapMap f (T (if i then 1 else -1)) • moduleRes f M i x
  rw [moduleRes_smul, lineLaurent_coordinate]

private theorem framedLattice_exhaust (f : X ⟶ projectiveLine K) [IsFinite f]
    (M : X.Modules) [M.IsQuasicoherent] (i : Bool) :
    letI := overlapGroundModule f M
    letI := overlapLaurentModule f M
    ∀ y : overlapModule f M,
      ∃ n : ℕ, (T (if i then (n : ℤ) else -(n : ℤ)) : LaurentPolynomial K) • y ∈
        framedLattice f M i := by
  intro y
  exact overlapModule_clears f M i y

set_option maxHeartbeats 1700000 in
-- Restrict the actual framed module on the two finite affine inverse images.
/-- For any genuinely framed quasi-coherent rank-one sheaf on the original
finite source, the two actual coefficient restrictions have surjective
twisted difference for all sufficiently high degrees. -/
theorem exists_actualFiniteProjectiveLine_framedModuleSectionDifference
    (f : X ⟶ projectiveLine K) [IsFinite f] (M : X.Modules) [M.IsQuasicoherent]
    {ι : Type} (V : ι → X.Opens)
    (F : ∀ i, M.over (V i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (V i)))
    (hV : iSup V = ⊤) :
    ∃ bound : ℕ, ∀ d ≥ bound, ∀ z : Γ(M, f ⁻¹ᵁ (lineOverlap K).opensRange),
      ∃ a : Γ(M, f ⁻¹ᵁ (linePolynomialChart K false).opensRange),
      ∃ b : Γ(M, f ⁻¹ᵁ (linePolynomialChart K true).opensRange),
        moduleRes f M true b -
          f.app (W K) (linePositivePowerTransition K d) • moduleRes f M false a = z := by
  let E := overlapModule f M
  let : Module K E := overlapGroundModule f M
  let : Module (LaurentPolynomial K) E := overlapLaurentModule f M
  let : IsScalarTower K (LaurentPolynomial K) E := overlapScalarTower f M
  let : Module.Finite (LaurentPolynomial K) E := overlapFramedModule_finite f M V F hV
  let P := framedLattice f M
  obtain ⟨bound, hBound⟩ := exists_actualLaurentModulePositiveDifference (P true) (P false)
    (framedLattice_stable f M true) (framedLattice_stable f M false)
    (framedLattice_exhaust f M true) (framedLattice_exhaust f M false)
  refine ⟨bound, fun d hd z => ?_⟩
  have hz : z ∈ P true ⊔ (P false).map (actualLaurentModuleShift (d : ℤ)) :=
    hBound d hd ▸ Submodule.mem_top
  obtain ⟨x, hx, _, ⟨y, hy, rfl⟩, h⟩ := Submodule.mem_sup.mp hz
  obtain ⟨b, rfl⟩ : x ∈ Set.range (moduleRes f M true) := hx
  obtain ⟨a, rfl⟩ : y ∈ Set.range (moduleRes f M false) := hy
  refine ⟨-a, b, ?_⟩
  rw [map_neg, smul_neg, sub_neg_eq_add]
  exact h

/-- The actual twisted difference quotient of the two source charts is
ground-finite in every integer degree for any genuinely framed source line. -/
theorem actualFiniteProjectiveLine_framedModuleDifference_finiteQuotient
    (f : X ⟶ projectiveLine K) [IsFinite f] (M : X.Modules) [M.IsQuasicoherent]
    {ι : Type} (V : ι → X.Opens)
    (F : ∀ i, M.over (V i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (V i)))
    (hV : iSup V = ⊤) (d : ℤ) :
    letI := overlapGroundModule f M
    letI := overlapLaurentModule f M
    letI := overlapScalarTower f M
    Module.Finite K (overlapModule f M ⧸
      (framedLattice f M true ⊔ (framedLattice f M false).map (actualLaurentModuleShift d))) := by
  let : Module K (overlapModule f M) := overlapGroundModule f M
  let : Module (LaurentPolynomial K) (overlapModule f M) := overlapLaurentModule f M
  let : IsScalarTower K (LaurentPolynomial K) (overlapModule f M) := overlapScalarTower f M
  let : Module.Finite (LaurentPolynomial K) (overlapModule f M) :=
    overlapFramedModule_finite f M V F hV
  exact actualLaurentModuleDifference_finiteQuotient
    (framedLattice f M true) (framedLattice f M false) d
    (framedLattice_stable f M true) (framedLattice_stable f M false)
    (framedLattice_exhaust f M true) (framedLattice_exhaust f M false)

private theorem laurentGround (k : K) :
    (overlapEval K).symm (LaurentPolynomial.C k) =
      affineGroundConstants (lineStructureMorphism K) (W K) k := by
  let l := lineOverlap K
  let e := affineImageSectionsIso l
  have hl : l ≫ lineStructureMorphism K =
      Spec.map (CommRingCat.ofHom (LaurentPolynomial.C : K →+* LaurentPolynomial K)) := by
    unfold l lineOverlap
    rw [Category.assoc, linePolynomialChart_ground K false, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    exact lineLaurent_constant false
  have ht : (l ≫ lineStructureMorphism K).appLE ⊤ ⊤ (by simp) =
      (l ≫ lineStructureMorphism K).appTop := by
    change (l ≫ lineStructureMorphism K).appTop ≫
      (Spec (CommRingCat.of (LaurentPolynomial K))).presheaf.map (𝟙 (op ⊤)) = _
    rw [(Spec (CommRingCat.of (LaurentPolynomial K))).presheaf.map_id (op ⊤),
      Category.comp_id]
  have he : affineGroundConstants (lineStructureMorphism K) (W K) ≫ e.hom =
      CommRingCat.ofHom (LaurentPolynomial.C : K →+* LaurentPolynomial K) := by
    dsimp only [e, affineImageSectionsIso, Iso.trans_hom, Iso.symm_hom]
    rw [imageSections_inv, affineGroundConstants, Category.assoc,
      ← Category.assoc _ _ (Scheme.ΓSpecIso _).hom,
      Scheme.Hom.appLE_comp_appLE, ht, hl,
      Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  apply (overlapEval K).injective
  have hc := ConcreteCategory.congr_hom he k
  change overlapEval K (affineGroundConstants (lineStructureMorphism K) (W K) k) =
    LaurentPolynomial.C k at hc
  rw [RingEquiv.apply_symm_apply, hc]

set_option maxHeartbeats 800000 in
-- The original affine ground constants respect the composition of both actual scheme maps.
private theorem framedOverlapGround (f : X ⟶ projectiveLine K) (k : K) :
    affineGroundConstants (f ≫ lineStructureMorphism K) (f ⁻¹ᵁ W K) k =
      overlapMap f (LaurentPolynomial.C k) := by
  have h : affineGroundConstants (lineStructureMorphism K) (W K) ≫ f.app (W K) =
      affineGroundConstants (f ≫ lineStructureMorphism K) (f ⁻¹ᵁ W K) := by
    unfold affineGroundConstants
    rw [Category.assoc, f.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
  change affineGroundConstants (f ≫ lineStructureMorphism K) (f ⁻¹ᵁ W K) k =
    f.app (W K) ((overlapEval K).symm (LaurentPolynomial.C k))
  rw [laurentGround, ← CommRingCat.comp_apply, h]

private abbrev groundSheaf (f : X ⟶ projectiveLine K) (M : X.Modules) :=
  (affineGroundModuleSheafFunctor (f ≫ lineStructureMorphism K)).obj M

private def overlapGroundEquiv (f : X ⟶ projectiveLine K) (M : X.Modules) :
    letI := overlapGroundModule f M
    (groundSheaf f M).obj.obj (op (f ⁻¹ᵁ W K)) ≃ₗ[K] overlapModule f M := by
  let : Module K (overlapModule f M) := overlapGroundModule f M
  refine { AddEquiv.refl _ with map_smul' := ?_ }
  intro k z
  change k • z = overlapMap f (LaurentPolynomial.C k) • (show overlapModule f M from z)
  rw [affineGroundModuleSheafFunctor_smul, framedOverlapGround]

private abbrev charts (f : X ⟶ projectiveLine K) (i : Bool) := f ⁻¹ᵁ O K i

private theorem chartOverlap_eq (f : X ⟶ projectiveLine K) :
    charts f false ⊓ charts f true = f ⁻¹ᵁ W K := by
  rw [← f.preimage_inf, ← lineOverlap_range]

private abbrev cechCharts (f : X ⟶ projectiveLine K) (i : Fin 2) : X.Opens :=
  charts f (decide (i = 1))

private theorem cechCharts_cover (f : X ⟶ projectiveLine K) : iSup (cechCharts f) = ⊤ := by
  have h0 : iSup (O K) = ⊤ := (lineTwoChartCover K).iSup_opensRange
  have hF : iSup (charts f) = ⊤ := by
    change (⨆ i, f ⁻¹ᵁ O K i) = ⊤
    rw [← f.preimage_iSup, h0, f.preimage_top]
  apply top_unique
  intro x _
  obtain ⟨b, hb⟩ := Opens.mem_iSup.mp (hF.symm ▸ Opens.mem_top x)
  cases b
  · exact Opens.mem_iSup.mpr ⟨0, hb⟩
  · exact Opens.mem_iSup.mpr ⟨1, hb⟩

private def overlapCechGroundEquiv (f : X ⟶ projectiveLine K) (M : X.Modules) :
    letI := overlapGroundModule f M
    (groundSheaf f M).obj.obj (op (charts f false ⊓ charts f true)) ≃ₗ[K]
      overlapModule f M :=
  letI := overlapGroundModule f M
  ((groundSheaf f M).obj.mapIso (eqToIso (chartOverlap_eq f).symm).op).toLinearEquiv ≪≫ₗ
    overlapGroundEquiv f M

set_option maxHeartbeats 2200000 in
-- Compare the coefficient action and both actual difference ranges before passing to native H¹.
/-- Every genuinely framed quasi-coherent source line of a finite map to the
original projective line has finite native H¹ over the original field. -/
theorem actualFiniteProjectiveLine_framedModule_nativeH1_finite
    (f : X ⟶ projectiveLine K) [IsFinite f] (M : X.Modules) [M.IsQuasicoherent]
    {ι : Type} (V : ι → X.Opens)
    (F : ∀ i, M.over (V i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (V i)))
    (hV : iSup V = ⊤) :
    Module.Finite K (actualNativeAffineModuleCohomology (f ≫ lineStructureMorphism K) M 1) := by
  let E := overlapModule f M
  let : Module K E := overlapGroundModule f M
  let : Module (LaurentPolynomial K) E := overlapLaurentModule f M
  let : IsScalarTower K (LaurentPolynomial K) E := overlapScalarTower f M
  let P := framedLattice f M
  have hShift : actualLaurentModuleShift (0 : ℤ) = (LinearMap.id : E →ₗ[K] E) := by
    ext x
    change (T 0 : LaurentPolynomial K) • x = x
    rw [T_zero, one_smul]
  have hFinite := actualFiniteProjectiveLine_framedModuleDifference_finiteQuotient f M V F hV 0
  change Module.Finite K (E ⧸ (P true ⊔ (P false).map (actualLaurentModuleShift 0))) at hFinite
  rw [hShift, Submodule.map_id] at hFinite
  let e := overlapCechGroundEquiv f M
  let D := actualTwoOpenDifference (groundSheaf f M) (charts f)
  have hD (a : (groundSheaf f M).obj.obj (op (charts f false)))
      (b : (groundSheaf f M).obj.obj (op (charts f true))) :
      e (D (a, b)) = moduleRes f M true b - moduleRes f M false a := by
    change (groundSheaf f M).obj.map (eqToHom (chartOverlap_eq f).symm).op
      ((groundSheaf f M).obj.map (homOfLE inf_le_right).op b -
        (groundSheaf f M).obj.map (homOfLE inf_le_left).op a) = _
    rw [map_sub]
    congr 1 <;> rw [← ConcreteCategory.comp_apply, ← Functor.map_comp] <;> rfl
  have hP : (LinearMap.range D).map e.toLinearMap = P true ⊔ P false := by
    ext z
    constructor
    · rintro ⟨_, ⟨⟨a, b⟩, rfl⟩, rfl⟩
      change e (D (a, b)) ∈ P true ⊔ P false
      rw [hD, sub_eq_add_neg]
      exact Submodule.mem_sup.mpr ⟨_, ⟨b, rfl⟩, _, (P false).neg_mem ⟨a, rfl⟩, rfl⟩
    · intro hz
      obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hz
      obtain ⟨b, rfl⟩ : x ∈ Set.range (moduleRes f M true) := hx
      obtain ⟨a, rfl⟩ : y ∈ Set.range (moduleRes f M false) := hy
      refine ⟨D (-a, b), ⟨(-a, b), rfl⟩, ?_⟩
      change e (D (-a, b)) = _
      rw [hD, map_neg, sub_neg_eq_add]
  let eQ := Submodule.Quotient.equiv (LinearMap.range D) (P true ⊔ P false) e hP
  let : Module.Finite K (E ⧸ (P true ⊔ P false)) := hFinite
  have hQ := Module.Finite.of_surjective eQ.symm.toLinearMap eQ.symm.surjective
  let : Module.Finite K (OpenCoverLinearCechH1 (groundSheaf f M) (cechCharts f)) :=
    actualTwoOpenCechLinearH1_finite_of_differenceQuotient (groundSheaf f M) (charts f) hQ
  let eH := actualAffineModuleCechH1LinearEquivNative (f ≫ lineStructureMorphism K) M
    (cechCharts f) (fun i => (isAffineOpen_opensRange
      (linePolynomialChart K (decide (i = 1)))).preimage f) (cechCharts_cover f)
  exact Module.Finite.of_surjective eH.toLinearMap eH.surjective

/-- Every genuinely framed quasi-coherent line on the original reduced
prestable nodal field fibre has finite native H¹ over its own ground field. -/
theorem actualNodalCurve_framedModule_nativeH1_finite [IsAlgClosed K] [IsReduced X]
    {genus : ℕ} (q : X ⟶ Spec (CommRingCat.of K)) (C : PrestableFieldFibre q genus)
    (M : X.Modules) [M.IsQuasicoherent] {ι : Type} (V : ι → X.Opens)
    (F : ∀ i, M.over (V i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (V i)))
    (hV : iSup V = ⊤) :
    Module.Finite K (actualNativeAffineModuleCohomology q M 1) := by
  obtain ⟨f, hf, hFinite⟩ := exists_actualNodalCurve_finiteProjectiveLineMap q C
  let : IsFinite f := hFinite
  exact hf ▸ actualFiniteProjectiveLine_framedModule_nativeH1_finite f M V F hV

end WP.AlgebraicGeometry.ProjectiveH1
