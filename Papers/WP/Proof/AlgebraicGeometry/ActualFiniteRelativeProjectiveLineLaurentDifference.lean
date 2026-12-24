import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeProjectiveLineLaurentCharts
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteProjectiveLineLaurentDifference
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineFramedModuleFlat
import Papers.WP.Proof.AlgebraicGeometry.ActualLocalizedFiniteProjectiveChartSplit
import Papers.WP.Proof.AlgebraicGeometry.ActualLaurentSplitChartCechModel
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Polynomial.Basic

/-! Laurent finiteness of the true two-chart difference over an arbitrary
affine ground on the original relative projective line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Polynomial LaurentPolynomial
open WP.Geometry.RelativeP1
open WP.AlgebraicGeometry.MarkedCurves WP.AlgebraicGeometry.AffineH1
open WP.AlgebraicGeometry.CurveGenus
open scoped WP.Geometry.RelativeP1

namespace WP.AlgebraicGeometry.ProjectiveH1

variable {K R : Type} [Field K] [CommRing R] {ρ : Polynomial K →+* R}
  {Y : Scheme.{0}}

private abbrev O (ρ : Polynomial K →+* R) (i : Bool) :=
  (polynomialChart K R ρ i).opensRange

private abbrev W (ρ : Polynomial K →+* R) := (laurentOverlap ρ).opensRange

private theorem hW (i : Bool) : W ρ ≤ O ρ i := by
  change (laurentOverlap ρ).opensRange ≤ _
  rw [laurentOverlap_range]
  cases i
  · exact inf_le_left
  · exact inf_le_right

private abbrev restrict {Y : Scheme.{0}} {U V : Y.Opens} (h : V ≤ U) :
    Γ(Y, U) →+* Γ(Y, V) := (Y.presheaf.map (homOfLE h).op).hom

private abbrev sourceRes (f : Y ⟶ Line K R ρ) (i : Bool) :=
  restrict (f.preimage_mono (hW (ρ := ρ) i))

private abbrev chartEval (ρ : Polynomial K →+* R) (i : Bool) :=
  (affineImageSectionsIso (polynomialChart K R ρ i)).commRingCatIsoToRingEquiv

private abbrev overlapEval (ρ : Polynomial K →+* R) :=
  (affineImageSectionsIso (laurentOverlap ρ)).commRingCatIsoToRingEquiv

private def overlapMap (f : Y ⟶ Line K R ρ) :
    LaurentPolynomial R →+* Γ(Y, f ⁻¹ᵁ W ρ) :=
  (f.app (W ρ)).hom.comp (overlapEval ρ).symm.toRingHom

private theorem chartMap_restrict (f : Y ⟶ Line K R ρ) (i : Bool) (a : Polynomial R) :
    sourceRes f i (f.app (O ρ i) ((chartEval ρ i).symm a)) =
      overlapMap f (overlapRingMap R i a) := by
  have h := ConcreteCategory.congr_hom (laurentOverlap_sections ρ i (hW i))
    ((chartEval ρ i).symm a)
  change overlapEval ρ (restrict (hW i) ((chartEval ρ i).symm a)) =
    overlapRingMap R i (chartEval ρ i ((chartEval ρ i).symm a)) at h
  rw [RingEquiv.apply_symm_apply] at h
  have hnat := (ConcreteCategory.congr_hom (f.naturality (homOfLE (hW i)).op)
    ((chartEval ρ i).symm a)).symm
  change sourceRes f i (f.app (O ρ i) ((chartEval ρ i).symm a)) =
    f.app (W ρ) (restrict (hW i) ((chartEval ρ i).symm a)) at hnat
  rw [hnat, overlapMap, RingHom.comp_apply]
  change f.app (W ρ) (restrict (hW i) ((chartEval ρ i).symm a)) =
    f.app (W ρ) ((overlapEval ρ).symm (overlapRingMap R i a))
  rw [← h, RingEquiv.symm_apply_apply]

private theorem coordinate (i : Bool) :
    overlapRingMap R i (X : Polynomial R) = T (if i then 1 else -1) := by
  cases i <;> exact overlapRingMap_X R _

private abbrev chartModule (f : Y ⟶ Line K R ρ) (M : Y.Modules) (i : Bool) :=
  Γ(M, f ⁻¹ᵁ O ρ i)

private abbrev overlapModule (f : Y ⟶ Line K R ρ) (M : Y.Modules) :=
  Γ(M, f ⁻¹ᵁ W ρ)

private abbrev chartCoefficient (f : Y ⟶ Line K R ρ) (i : Bool) :
    Polynomial R →+* Γ(Y, f ⁻¹ᵁ O ρ i) :=
  (f.app (O ρ i)).hom.comp (chartEval ρ i).symm.toRingHom

private abbrev moduleRes (f : Y ⟶ Line K R ρ) (M : Y.Modules) (i : Bool) :=
  openModuleRestriction M (f.preimage_mono (hW (ρ := ρ) i))

private theorem moduleRes_smul (f : Y ⟶ Line K R ρ) (M : Y.Modules) (i : Bool)
    (a : Polynomial R) (x : chartModule f M i) :
    moduleRes f M i (chartCoefficient f i a • x) =
      overlapMap f (overlapRingMap R i a) • moduleRes f M i x := by
  rw [map_smulₛₗ]
  change sourceRes f i (chartCoefficient f i a) • moduleRes f M i x = _
  rw [show sourceRes f i (chartCoefficient f i a) =
    overlapMap f (overlapRingMap R i a) from chartMap_restrict f i a]

private abbrev chartGroundModule (f : Y ⟶ Line K R ρ) (M : Y.Modules) (i : Bool) :
    Module R (chartModule f M i) :=
  Module.compHom _ ((chartCoefficient f i).comp Polynomial.C)

private abbrev overlapGroundModule (f : Y ⟶ Line K R ρ) (M : Y.Modules) :
    Module R (overlapModule f M) :=
  Module.compHom _ ((overlapMap f).comp LaurentPolynomial.C)

private abbrev overlapLaurentModule (f : Y ⟶ Line K R ρ) (M : Y.Modules) :
    Module (LaurentPolynomial R) (overlapModule f M) :=
  Module.compHom _ (overlapMap f)

private def moduleResGround (f : Y ⟶ Line K R ρ) (M : Y.Modules) (i : Bool) :
    letI := chartGroundModule f M i
    letI := overlapGroundModule f M
    chartModule f M i →ₗ[R] overlapModule f M := by
  let : Module R (chartModule f M i) := chartGroundModule f M i
  let : Module R (overlapModule f M) := overlapGroundModule f M
  exact ⟨(moduleRes f M i).toAddHom, fun k x => by
    change moduleRes f M i (chartCoefficient f i (Polynomial.C k) • x) =
      overlapMap f (LaurentPolynomial.C k) • moduleRes f M i x
    rw [moduleRes_smul, overlapRingMap_C R]⟩

private theorem overlapModule_clears (f : Y ⟶ Line K R ρ) [IsFinite f]
    (M : Y.Modules) [M.IsQuasicoherent] (i : Bool) (z : overlapModule f M) :
    ∃ n : ℕ, overlapMap f (T (if i then (n : ℤ) else -(n : ℤ))) • z ∈
      Set.range (moduleRes f M i) := by
  let c := chartCoefficient f i (Polynomial.X : Polynomial R)
  have hc : Y.basicOpen c = f ⁻¹ᵁ W ρ := by
    change Y.basicOpen (f.app (O ρ i) ((chartEval ρ i).symm (X : Polynomial R))) = _
    rw [← Scheme.preimage_basicOpen]
    change f ⁻¹ᵁ (Line K R ρ).basicOpen
      ((affineImageSectionsIso (polynomialChart K R ρ i)).inv X) = _
    rw [laurentOverlap_basicOpen ρ i]
  have hU : IsAffineOpen (f ⁻¹ᵁ O ρ i) :=
    (isAffineOpen_opensRange (polynomialChart K R ρ i)).preimage f
  have H (D : Y.Opens) (u : D = Y.basicOpen c) (h : D ≤ f ⁻¹ᵁ O ρ i) :
      letI := Module.compHom Γ(M, D) (openCoefficientRestriction h)
      IsLocalizedModule.Away c (actualAffineModuleRestriction M D h) := by
    subst D
    exact actualAffineOpenModule_basicOpenLocalization hU M c
  have hLoc := H _ hc.symm (f.preimage_mono (hW i))
  let : Module Γ(Y, f ⁻¹ᵁ O ρ i) (overlapModule f M) :=
    Module.compHom _ (sourceRes f i)
  let := hLoc
  obtain ⟨n, x, hx⟩ := IsLocalizedModule.Away.surj
    (actualAffineModuleRestriction M (f ⁻¹ᵁ W ρ) (f.preimage_mono (hW i))) c z
  change (sourceRes f i (c ^ n)) • z = moduleRes f M i x at hx
  have hp : (sourceRes f i c) ^ n = overlapMap f (T (if i then (n : ℤ) else -(n : ℤ))) := by
    rw [show sourceRes f i c = overlapMap f (T (if i then 1 else -1)) from
      (chartMap_restrict f i Polynomial.X).trans
        (congrArg (overlapMap f) (coordinate i))]
    rw [← map_pow, T_pow]
    cases i <;> simp
  rw [map_pow, hp] at hx
  exact ⟨n, x, hx.symm⟩

private theorem overlapFramedModule_finite (f : Y ⟶ Line K R ρ) [IsFinite f]
    (M : Y.Modules) [M.IsQuasicoherent] {ι : Type} (V : ι → Y.Opens)
    (F : ∀ i, M.over (V i) ≅ SheafOfModules.unit (Y.ringCatSheaf.over (V i)))
    (hV : iSup V = ⊤) :
    letI := overlapLaurentModule f M
    Module.Finite (LaurentPolynomial R) (overlapModule f M) := by
  let A := Γ(Line K R ρ, W ρ)
  let B := overlapModule f M
  let : Algebra (LaurentPolynomial R) A := (overlapEval ρ).symm.toRingHom.toAlgebra
  let : Module A B := Module.compHom B (f.app (W ρ)).hom
  let : Module (LaurentPolynomial R) B := overlapLaurentModule f M
  let : IsScalarTower (LaurentPolynomial R) A B :=
    ⟨fun _ _ _ => by
      rw [Algebra.smul_def]
      exact mul_smul _ _ _⟩
  let : Module.Finite (LaurentPolynomial R) A := (overlapEval ρ).symm.finite
  let : Module.Finite A B := actualFiniteFramedModule_affineSections_finite f M V F hV _
    (isAffineOpen_opensRange (laurentOverlap ρ))
  exact Module.Finite.trans A B

private theorem overlapScalarTower (f : Y ⟶ Line K R ρ) (M : Y.Modules) :
    letI := overlapGroundModule f M
    letI := overlapLaurentModule f M
    IsScalarTower R (LaurentPolynomial R) (overlapModule f M) := by
  let : Module R (overlapModule f M) := overlapGroundModule f M
  let : Module (LaurentPolynomial R) (overlapModule f M) := overlapLaurentModule f M
  change IsScalarTower R (LaurentPolynomial R) (overlapModule f M)
  constructor
  intro k t x
  change overlapMap f (k • t) • x =
    overlapMap f (LaurentPolynomial.C k) • (overlapMap f t • x)
  rw [Algebra.smul_def, ← LaurentPolynomial.C_eq_algebraMap, map_mul, mul_smul]

private abbrev framedLattice (f : Y ⟶ Line K R ρ) (M : Y.Modules) (i : Bool) :
    letI := overlapGroundModule f M
    Submodule R (overlapModule f M) :=
  letI := overlapGroundModule f M
  letI := chartGroundModule f M i
  LinearMap.range (moduleResGround f M i)

private theorem framedLattice_stable (f : Y ⟶ Line K R ρ) (M : Y.Modules) (i : Bool) :
    letI := overlapGroundModule f M
    letI := overlapLaurentModule f M
    ∀ y ∈ framedLattice f M i,
      (T (if i then 1 else -1) : LaurentPolynomial R) • y ∈ framedLattice f M i := by
  intro y hy
  obtain ⟨x, rfl⟩ : y ∈ Set.range (moduleRes f M i) := hy
  refine ⟨chartCoefficient f i Polynomial.X • x, ?_⟩
  change moduleRes f M i (chartCoefficient f i Polynomial.X • x) =
    overlapMap f (T (if i then 1 else -1)) • moduleRes f M i x
  rw [moduleRes_smul, coordinate]

private theorem framedLattice_exhaust (f : Y ⟶ Line K R ρ) [IsFinite f]
    (M : Y.Modules) [M.IsQuasicoherent] (i : Bool) :
    letI := overlapGroundModule f M
    letI := overlapLaurentModule f M
    ∀ y : overlapModule f M,
      ∃ n : ℕ, (T (if i then (n : ℤ) else -(n : ℤ)) : LaurentPolynomial R) • y ∈
        framedLattice f M i := by
  intro y
  exact overlapModule_clears f M i y

/-- The actual twisted difference quotient of the two source charts is
ground-finite in every integer degree for any genuinely framed source line. -/
theorem actualFiniteRelativeProjectiveLine_framedModuleDifference_finiteQuotient
    (f : Y ⟶ Line K R ρ) [IsFinite f] (M : Y.Modules) [M.IsQuasicoherent]
    {ι : Type} (V : ι → Y.Opens)
    (F : ∀ i, M.over (V i) ≅ SheafOfModules.unit (Y.ringCatSheaf.over (V i)))
    (hV : iSup V = ⊤) (d : ℤ) :
    letI := overlapGroundModule f M
    letI := overlapLaurentModule f M
    letI := overlapScalarTower f M
    Module.Finite R (overlapModule f M ⧸
      (framedLattice f M true ⊔ (framedLattice f M false).map (actualLaurentModuleShift d))) := by
  let : Module R (overlapModule f M) := overlapGroundModule f M
  let : Module (LaurentPolynomial R) (overlapModule f M) := overlapLaurentModule f M
  let : IsScalarTower R (LaurentPolynomial R) (overlapModule f M) := overlapScalarTower f M
  let : Module.Finite (LaurentPolynomial R) (overlapModule f M) :=
    overlapFramedModule_finite f M V F hV
  exact actualLaurentModuleDifference_finiteQuotient
    (framedLattice f M true) (framedLattice f M false) d
    (framedLattice_stable f M true) (framedLattice_stable f M false)
    (framedLattice_exhaust f M true) (framedLattice_exhaust f M false)

private theorem laurentGround (k : R) :
    (overlapEval ρ).symm (LaurentPolynomial.C k) =
      affineGroundConstants (toBase K R ρ) (W ρ) k := by
  let l := laurentOverlap ρ
  let e := affineImageSectionsIso l
  have hl : l ≫ toBase K R ρ =
      Spec.map (CommRingCat.ofHom (LaurentPolynomial.C : R →+* LaurentPolynomial R)) := by
    change (overlapMorphism R false ≫ polynomialChart K R ρ false) ≫ _ = _
    rw [Category.assoc, polynomialChart_ground, overlap_ground]
    rfl
  have ht : (l ≫ toBase K R ρ).appLE ⊤ ⊤ (by simp) =
      (l ≫ toBase K R ρ).appTop := by
    change (l ≫ toBase K R ρ).appTop ≫
      (Spec (CommRingCat.of (LaurentPolynomial R))).presheaf.map (𝟙 (op ⊤)) = _
    rw [(Spec (CommRingCat.of (LaurentPolynomial R))).presheaf.map_id (op ⊤),
      Category.comp_id]
  have he : affineGroundConstants (toBase K R ρ) (W ρ) ≫ e.hom =
      CommRingCat.ofHom (LaurentPolynomial.C : R →+* LaurentPolynomial R) := by
    dsimp only [e, affineImageSectionsIso, Iso.trans_hom, Iso.symm_hom]
    rw [imageSections_inv, affineGroundConstants, Category.assoc,
      ← Category.assoc _ _ (Scheme.ΓSpecIso _).hom,
      Scheme.Hom.appLE_comp_appLE, ht, hl,
      Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  apply (overlapEval ρ).injective
  have hc := ConcreteCategory.congr_hom he k
  change overlapEval ρ (affineGroundConstants (toBase K R ρ) (W ρ) k) =
    LaurentPolynomial.C k at hc
  rw [RingEquiv.apply_symm_apply, hc]

set_option maxHeartbeats 800000 in
-- The original affine ground constants respect the composition of both actual scheme maps.
private theorem framedOverlapGround (f : Y ⟶ Line K R ρ) (k : R) :
    affineGroundConstants (f ≫ toBase K R ρ) (f ⁻¹ᵁ W ρ) k =
      overlapMap f (LaurentPolynomial.C k) := by
  have h : affineGroundConstants (toBase K R ρ) (W ρ) ≫ f.app (W ρ) =
      affineGroundConstants (f ≫ toBase K R ρ) (f ⁻¹ᵁ W ρ) := by
    unfold affineGroundConstants
    rw [Category.assoc, f.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
  change affineGroundConstants (f ≫ toBase K R ρ) (f ⁻¹ᵁ W ρ) k =
    f.app (W ρ) ((overlapEval ρ).symm (LaurentPolynomial.C k))
  rw [laurentGround, ← CommRingCat.comp_apply, h]

private abbrev groundSheaf (f : Y ⟶ Line K R ρ) (M : Y.Modules) :=
  (affineGroundModuleSheafFunctor (f ≫ toBase K R ρ)).obj M

private def overlapGroundEquiv (f : Y ⟶ Line K R ρ) (M : Y.Modules) :
    letI := overlapGroundModule f M
    (groundSheaf f M).obj.obj (op (f ⁻¹ᵁ W ρ)) ≃ₗ[R] overlapModule f M := by
  let : Module R (overlapModule f M) := overlapGroundModule f M
  refine { AddEquiv.refl _ with map_smul' := ?_ }
  intro k z
  change k • z = overlapMap f (LaurentPolynomial.C k) • (show overlapModule f M from z)
  rw [affineGroundModuleSheafFunctor_smul, framedOverlapGround]

private abbrev charts (f : Y ⟶ Line K R ρ) (i : Bool) := f ⁻¹ᵁ O ρ i

private theorem chartOverlap_eq (f : Y ⟶ Line K R ρ) :
    charts f false ⊓ charts f true = f ⁻¹ᵁ W ρ := by
  rw [← f.preimage_inf, ← laurentOverlap_range]

private def overlapCechGroundEquiv (f : Y ⟶ Line K R ρ) (M : Y.Modules) :
    letI := overlapGroundModule f M
    (groundSheaf f M).obj.obj (op (charts f false ⊓ charts f true)) ≃ₗ[R]
      overlapModule f M :=
  letI := overlapGroundModule f M
  ((groundSheaf f M).obj.mapIso (eqToIso (chartOverlap_eq f).symm).op).toLinearEquiv ≪≫ₗ
    overlapGroundEquiv f M

set_option maxHeartbeats 2200000 in
-- Compare the coefficient action and both actual difference ranges before passing to native H¹.
/-- The difference quotient for the actual two inverse-image charts is finite
over the original arbitrary ground ring. -/
theorem actualFiniteRelativeProjectiveLine_framedModule_twoOpenDifference_finiteQuotient
    (f : Y ⟶ Line K R ρ) [IsFinite f] (M : Y.Modules) [M.IsQuasicoherent]
    {ι : Type} (V : ι → Y.Opens)
    (F : ∀ i, M.over (V i) ≅ SheafOfModules.unit (Y.ringCatSheaf.over (V i)))
    (hV : iSup V = ⊤) :
    Module.Finite R ((groundSheaf f M).obj.obj (op (charts f false ⊓ charts f true)) ⧸
      LinearMap.range (actualTwoOpenDifference (groundSheaf f M) (charts f))) := by
  let E := overlapModule f M
  let : Module R E := overlapGroundModule f M
  let : Module (LaurentPolynomial R) E := overlapLaurentModule f M
  let : IsScalarTower R (LaurentPolynomial R) E := overlapScalarTower f M
  let P := framedLattice f M
  have hShift : actualLaurentModuleShift (0 : ℤ) = (LinearMap.id : E →ₗ[R] E) := by
    ext x
    change (T 0 : LaurentPolynomial R) • x = x
    rw [T_zero, one_smul]
  have hFinite :=
    actualFiniteRelativeProjectiveLine_framedModuleDifference_finiteQuotient f M V F hV 0
  change Module.Finite R (E ⧸ (P true ⊔ (P false).map (actualLaurentModuleShift 0)))
    at hFinite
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
  let : Module.Finite R (E ⧸ (P true ⊔ P false)) := hFinite
  exact Module.Finite.of_surjective eQ.symm.toLinearMap eQ.symm.surjective

/-- The genuine polynomial coordinate action on the actual affine
inverse image of a relative projective chart. -/
abbrev actualFiniteRelativeLineChartCoefficient (f : Y ⟶ Line K R ρ) (i : Bool) :
    Polynomial R →+* Γ(Y, f ⁻¹ᵁ O ρ i) :=
  chartCoefficient f i

/-- The Laurent coordinate action on the actual shared affine overlap. -/
abbrev actualFiniteRelativeLineOverlapCoefficient (f : Y ⟶ Line K R ρ) :
    LaurentPolynomial R →+* Γ(Y, f ⁻¹ᵁ W ρ) :=
  overlapMap f

set_option maxHeartbeats 900000 in
-- Compose the actual chart flatness through the polynomial coordinate isomorphism.
/-- Over a noetherian ground, sections of an actual framed line on a
finite flat relative projective chart are finite projective over its
genuine polynomial coordinate ring. -/
theorem actualFiniteFlatRelativeProjectiveLine_framedModuleChart_finiteProjective
    [IsNoetherianRing R] (f : Y ⟶ Line K R ρ) [IsFinite f] [Flat f]
    (M : Y.Modules) [M.IsQuasicoherent]
    {ι : Type} (V : ι → Y.Opens)
    (F : ∀ i, M.over (V i) ≅ SheafOfModules.unit (Y.ringCatSheaf.over (V i)))
    (hV : iSup V = ⊤) (i : Bool) :
    let B := Γ(M, f ⁻¹ᵁ O ρ i)
    letI := Module.compHom B (actualFiniteRelativeLineChartCoefficient f i)
    Module.Finite (Polynomial R) B ∧ Module.Projective (Polynomial R) B := by
  let U := O ρ i
  let A := Γ(Line K R ρ, U)
  let B := Γ(M, f ⁻¹ᵁ U)
  let a := (chartEval ρ i).symm.toRingHom
  let : Algebra (Polynomial R) A := a.toAlgebra
  let : Module A B := Module.compHom B (f.app U).hom
  let : Module (Polynomial R) B := Module.compHom B (chartCoefficient f i)
  let : IsScalarTower (Polynomial R) A B :=
    ⟨fun k a₀ x => by
      change f.app U (k • a₀) • x = f.app U (a k) • (f.app U a₀ • x)
      rw [Algebra.smul_def, show algebraMap (Polynomial R) A k = a k from rfl,
        map_mul, mul_smul]⟩
  let : Module.Finite (Polynomial R) A := (chartEval ρ i).symm.finite
  let : Module.Flat (Polynomial R) A :=
    RingHom.Flat.of_bijective (chartEval ρ i).symm.bijective
  let hU := isAffineOpen_opensRange (polynomialChart K R ρ i)
  let : Module.Finite A B := actualFiniteFramedModule_affineSections_finite f M V F hV U hU
  let : Module.Flat A B := actualFiniteFlatFramedModule_affineSections_flat f M V F hV U hU
  let : Module.Finite (Polynomial R) B := Module.Finite.trans A B
  let : Module.Flat (Polynomial R) B := Module.Flat.trans (Polynomial R) A B
  let : Module.FinitePresentation (Polynomial R) B :=
    Module.finitePresentation_of_finite (R := Polynomial R) (M := B)
  exact ⟨inferInstance, Module.Flat.projective_of_finitePresentation⟩

/-- The literal source restriction to the actual relative Laurent
overlap, keeping the signed original polynomial action. -/
def actualFiniteRelativeLineChartRestriction (f : Y ⟶ Line K R ρ)
    (M : Y.Modules) (i : Bool) :
    letI := Module.compHom (chartModule f M i) (chartCoefficient f i)
    letI := Module.compHom (overlapModule f M) ((overlapMap f).comp (overlapRingMap R i))
    chartModule f M i →ₗ[Polynomial R] overlapModule f M := by
  let : Module (Polynomial R) (chartModule f M i) := Module.compHom _ (chartCoefficient f i)
  let : Module (Polynomial R) (overlapModule f M) :=
    Module.compHom _ ((overlapMap f).comp (overlapRingMap R i))
  exact ⟨(moduleRes f M i).toAddHom, moduleRes_smul f M i⟩

/-- Each original affine source chart restricts to the actual
localization at the polynomial coordinate on the Laurent overlap. -/
theorem actualFiniteRelativeLineChartRestriction_isLocalized (f : Y ⟶ Line K R ρ)
    [IsFinite f] (M : Y.Modules) [M.IsQuasicoherent] (i : Bool) :
    letI := Module.compHom (chartModule f M i) (chartCoefficient f i)
    letI := Module.compHom (overlapModule f M) ((overlapMap f).comp (overlapRingMap R i))
    IsLocalizedModule.Away (Polynomial.X : Polynomial R)
      (actualFiniteRelativeLineChartRestriction f M i) := by
  let P := Polynomial R
  let A := Γ(Y, f ⁻¹ᵁ O ρ i)
  let : Algebra P A := (chartCoefficient f i).toAlgebra
  let : Module A (overlapModule f M) := Module.compHom _ (sourceRes f i)
  let : Module P (chartModule f M i) := Module.compHom _ (chartCoefficient f i)
  let : Module P (overlapModule f M) :=
    Module.compHom _ ((overlapMap f).comp (overlapRingMap R i))
  let : IsScalarTower P A (chartModule f M i) :=
    IsScalarTower.of_compHom P A (chartModule f M i)
  let : IsScalarTower P A (overlapModule f M) :=
    ⟨fun x a z => by
      change sourceRes f i (x • a) • z =
        overlapMap f (overlapRingMap R i x) • (sourceRes f i a • z)
      rw [Algebra.smul_def, map_mul, mul_smul]
      exact congrArg (· • (sourceRes f i a • z)) (chartMap_restrict f i x)⟩
  let x := chartCoefficient f i (Polynomial.X : P)
  have hx : Y.basicOpen x = f ⁻¹ᵁ W ρ := by
    change Y.basicOpen (f.app (O ρ i)
      ((affineImageSectionsIso (polynomialChart K R ρ i)).inv (X : P))) = _
    rw [← Scheme.preimage_basicOpen, laurentOverlap_basicOpen ρ i]
  let hA := (isAffineOpen_opensRange (polynomialChart K R ρ i)).preimage f
  have hLocal (D : Y.Opens) (h : D = Y.basicOpen x) (le : D ≤ f ⁻¹ᵁ O ρ i) :
      letI := Module.compHom Γ(M, D) (openCoefficientRestriction le)
      IsLocalizedModule.Away x (actualAffineModuleRestriction M D le) := by
    subst D
    exact actualAffineOpenModule_basicOpenLocalization hA M x
  let hle := f.preimage_mono (hW (ρ := ρ) i)
  let : IsLocalizedModule.Away x (actualAffineModuleRestriction M (f ⁻¹ᵁ W ρ) hle) :=
    hLocal _ hx.symm hle
  exact IsLocalizedModule.restrictScalars_powers (Polynomial.X : P)
    (actualAffineModuleRestriction M (f ⁻¹ᵁ W ρ) hle)

/-- Each original signed overlap ring map is the actual polynomial
localization at its affine chart coordinate. -/
theorem actualRelativeProjectiveLine_overlapRingMap_isLocalization (i : Bool) :
    letI := (overlapRingMap R i).toAlgebra
    IsLocalization.Away (Polynomial.X : Polynomial R) (LaurentPolynomial R) := by
  cases i
  · let e := (LaurentPolynomial.invert (R := R)).toRingEquiv
    have h := (IsLocalization.isLocalization_iff_of_ringEquiv
      (Submonoid.powers (Polynomial.X : Polynomial R)) e).mp
      (LaurentPolynomial.isLocalization (R := R))
    rw [negative_overlap R, positive_overlap R]
    exact h
  · have h : (algebraMap (Polynomial R) (LaurentPolynomial R)).toAlgebra =
        LaurentPolynomial.algebraPolynomial R := by
      apply Algebra.algebra_ext
      intro x
      rfl
    rw [positive_overlap R]
    change @IsLocalization.Away _ _ _ _ _
      ((algebraMap (Polynomial R) (LaurentPolynomial R)).toAlgebra)
    rw [h]
    exact LaurentPolynomial.isLocalization

set_option maxHeartbeats 1150000 in
-- Keep the actual chart coefficient action and the whole signed Laurent localization.
/-- A real finite projective chart of a framed relative finite flat
projection has a finite free retract compatible with its actual affine
restriction and the signed original Laurent scalar map. -/
theorem actualFiniteFlatRelativeProjectiveLine_exists_localizedChartSplit
    [IsNoetherianRing R] (f : Y ⟶ Line K R ρ) [IsFinite f] [Flat f]
    (M : Y.Modules) [M.IsQuasicoherent]
    {ι : Type} (V : ι → Y.Opens)
    (F : ∀ i, M.over (V i) ≅ SheafOfModules.unit (Y.ringCatSheaf.over (V i)))
    (hV : iSup V = ⊤) (i : Bool) :
    let P := Polynomial R
    let L := LaurentPolynomial R
    let B := chartModule f M i
    let E := overlapModule f M
    letI := Module.compHom B (chartCoefficient f i)
    letI := (overlapRingMap R i).toAlgebra
    letI := overlapLaurentModule f M
    ∃ (n : ℕ) (j : B →ₗ[P] (Fin n →₀ P)) (s : (Fin n →₀ P) →ₗ[P] B)
      (J : E →ₗ[L] (Fin n →₀ L)) (S : (Fin n →₀ L) →ₗ[L] E),
      s.comp j = LinearMap.id ∧ S.comp J = LinearMap.id ∧
      (∀ x, J (moduleRes f M i x) = actualLocalizedProjectiveFreeRestriction n (j x)) ∧
      (∀ x, S (actualLocalizedProjectiveFreeRestriction n x) = moduleRes f M i (s x)) := by
  let P := Polynomial R
  let L := LaurentPolynomial R
  let B := chartModule f M i
  let E := overlapModule f M
  let : Algebra P L := (overlapRingMap R i).toAlgebra
  let : Module P B := Module.compHom _ (chartCoefficient f i)
  let : Module L E := overlapLaurentModule f M
  let : Module P E := Module.compHom _ ((overlapMap f).comp (overlapRingMap R i))
  let : IsScalarTower P L E :=
    ⟨fun a b x => by
      change overlapMap f (a • b) • x =
        overlapMap f (overlapRingMap R i a) • (overlapMap f b • x)
      rw [Algebra.smul_def, show algebraMap P L a = overlapRingMap R i a from rfl,
        map_mul, mul_smul]⟩
  let : IsLocalization.Away (Polynomial.X : P) L :=
    actualRelativeProjectiveLine_overlapRingMap_isLocalization i
  let : IsLocalizedModule.Away (Polynomial.X : P)
      (actualFiniteRelativeLineChartRestriction f M i) :=
    actualFiniteRelativeLineChartRestriction_isLocalized f M i
  let hB := actualFiniteFlatRelativeProjectiveLine_framedModuleChart_finiteProjective f M V F hV i
  let : Module.Finite P B := hB.1
  let : Module.Projective P B := hB.2
  exact actualFiniteProjectiveChart_exists_localizedSplit
    (Submonoid.powers (Polynomial.X : P)) (actualFiniteRelativeLineChartRestriction f M i)

set_option maxHeartbeats 900000 in
-- Read the original affine ground constants in the coordinate ring of the chart.
private theorem chartGroundConstants (f : Y ⟶ Line K R ρ) (i : Bool) (a : R) :
    affineGroundConstants (f ≫ toBase K R ρ) (charts f i) a =
      chartCoefficient f i (Polynomial.C a) := by
  let j := polynomialChart K R ρ i
  let e := affineImageSectionsIso j
  let π := toBase K R ρ
  have ht : (j ≫ π).appLE ⊤ ⊤ (by simp) = (j ≫ π).appTop := by
    change (j ≫ π).appTop ≫ (Spec (CommRingCat.of (Polynomial R))).presheaf.map (𝟙 (op ⊤)) = _
    rw [(Spec (CommRingCat.of (Polynomial R))).presheaf.map_id (op ⊤), Category.comp_id]
  have h : affineGroundConstants π (O ρ i) ≫ e.hom =
      CommRingCat.ofHom (Polynomial.C : R →+* Polynomial R) := by
    dsimp only [e, affineImageSectionsIso, Iso.trans_hom, Iso.symm_hom]
    rw [imageSections_inv, affineGroundConstants, Category.assoc,
      ← Category.assoc _ _ (Scheme.ΓSpecIso _).hom, Scheme.Hom.appLE_comp_appLE, ht,
      polynomialChart_ground, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
    rfl
  have ha : affineGroundConstants π (O ρ i) a = e.inv (Polynomial.C a) := by
    apply (ConcreteCategory.bijective_of_isIso e.hom).injective
    have hz := ConcreteCategory.congr_hom h a
    change e.hom (affineGroundConstants π (O ρ i) a) = Polynomial.C a at hz
    rw [hz, ← ConcreteCategory.comp_apply, Iso.inv_hom_id, ConcreteCategory.id_apply]
  have hf : affineGroundConstants π (O ρ i) ≫ f.app (O ρ i) =
      affineGroundConstants (f ≫ π) (charts f i) := by
    unfold affineGroundConstants
    rw [Category.assoc, f.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
  change affineGroundConstants (f ≫ π) (charts f i) a = f.app (O ρ i) (e.inv (Polynomial.C a))
  rw [← ha, ← ConcreteCategory.comp_apply, hf]

private def chartGroundEquiv (f : Y ⟶ Line K R ρ) (M : Y.Modules) (i : Bool) :
    letI := chartGroundModule f M i
    (groundSheaf f M).obj.obj (op (charts f i)) ≃ₗ[R] chartModule f M i := by
  let : Module R (chartModule f M i) := chartGroundModule f M i
  refine { AddEquiv.refl _ with map_smul' := ?_ }
  intro a x
  change a • x = chartCoefficient f i (Polynomial.C a) • (show chartModule f M i from x)
  rw [affineGroundModuleSheafFunctor_smul, chartGroundConstants]

private theorem polynomialChartRestriction_overlapRing (i : Bool) {J : Type}
    (v : J →₀ Polynomial R) :
    actualPolynomialLaurentChartRestriction i v =
      Finsupp.mapRange (overlapRingMap R i) (map_zero _) v := by
  apply Finsupp.ext
  intro j
  change actualPolynomialLaurentChartScalar i (v j) = overlapRingMap R i (v j)
  cases i
  · rw [negative_overlap R, positive_overlap R]
    rfl
  · rw [positive_overlap R]
    rfl

set_option maxHeartbeats 1600000 in
-- The finite projective model applies to the literal ground two-open difference.
/-- The two inverse-image charts for a finite flat morphism to the original
relative projective line give a finite projective remainder of the actual
Čech difference over the original noetherian affine base. -/
theorem actualFiniteFlatRelativeProjectiveLine_framedModule_twoOpenDifference_finiteProjectiveModel
    [IsNoetherianRing R] (f : Y ⟶ Line K R ρ) [IsFinite f] [Flat f]
    (M : Y.Modules) [M.IsQuasicoherent] {ι : Type} (V : ι → Y.Opens)
    (F : ∀ i, M.over (V i) ≅ SheafOfModules.unit (Y.ringCatSheaf.over (V i)))
    (hV : iSup V = ⊤) :
    ∃ (T A B : ModuleCat.{0} R) (d : A →ₗ[R] B)
      (e₀ : ((groundSheaf f M).obj.obj (op (charts f false)) ×
        (groundSheaf f M).obj.obj (op (charts f true))) ≃ₗ[R] T × A)
      (e₁ : (groundSheaf f M).obj.obj (op (charts f false ⊓ charts f true)) ≃ₗ[R] T × B),
      Module.Finite R A ∧ Module.Projective R A ∧ Module.Finite R B ∧ Module.Projective R B ∧
      ∀ x, e₁ (actualTwoOpenDifference (groundSheaf f M) (charts f) x) =
        (LinearMap.id.prodMap d) (e₀ x) := by
  let P := Polynomial R
  let L := LaurentPolynomial R
  let C := chartModule f M
  let E := overlapModule f M
  let (i : Bool) : Module R (C i) := chartGroundModule f M i
  let (i : Bool) : Module P (C i) := Module.compHom _ (chartCoefficient f i)
  let : Module L E := overlapLaurentModule f M
  let : Module R E := overlapGroundModule f M
  let (i : Bool) : IsScalarTower R P (C i) := IsScalarTower.of_compHom R P (C i)
  let : IsScalarTower R L E := overlapScalarTower f M
  have hs (i : Bool) : Nonempty (ActualLaurentChartSplit i (moduleResGround f M i)) := by
    obtain ⟨n, j, s, J, S, h₀, h₁, hj, hs⟩ :=
      actualFiniteFlatRelativeProjectiveLine_exists_localizedChartSplit f M V F hV i
    refine ⟨⟨n, j, s, J, S, h₀, h₁, ?_, ?_⟩⟩
    · intro x
      rw [polynomialChartRestriction_overlapRing]
      exact hj x
    · intro x
      rw [polynomialChartRestriction_overlapRing]
      exact hs x
  obtain ⟨T, A, B, d, e₀, e₁, hAf, hAp, hBf, hBp, he⟩ :=
    actualLaurentSplitChartDifference_finiteProjectiveModel (hs true).some (hs false).some
  let a := (chartGroundEquiv f M false).prodCongr (chartGroundEquiv f M true)
  let eS := a.trans (LinearEquiv.prodComm R _ _)
  let b := overlapCechGroundEquiv f M
  let eT := b.trans (LinearEquiv.neg R)
  let D₀ := actualTwoOpenDifference (groundSheaf f M) (charts f)
  have hD (a : (groundSheaf f M).obj.obj (op (charts f false)))
      (b₀ : (groundSheaf f M).obj.obj (op (charts f true))) :
      b (D₀ (a, b₀)) = moduleRes f M true b₀ - moduleRes f M false a := by
    change (groundSheaf f M).obj.map (eqToHom (chartOverlap_eq f).symm).op
      ((groundSheaf f M).obj.map (homOfLE inf_le_right).op b₀ -
        (groundSheaf f M).obj.map (homOfLE inf_le_left).op a) = _
    rw [map_sub]
    congr 1 <;> rw [← ConcreteCategory.comp_apply, ← Functor.map_comp] <;> rfl
  refine ⟨T, A, B, d,
    eS.trans e₀, eT.trans e₁, hAf, hAp, hBf, hBp, ?_⟩
  intro x
  change e₁ (-(b (D₀ x))) = (LinearMap.id.prodMap d) (e₀ (eS x))
  rw [hD]
  have hx : ((-moduleResGround f M true).coprod (moduleResGround f M false)) (eS x) =
      moduleRes f M false x.1 - moduleRes f M true x.2 := by
    change -(moduleRes f M true x.2) + moduleRes f M false x.1 = _
    exact (sub_eq_neg_add _ _).symm
  exact (congrArg e₁ (neg_sub _ _)).trans ((congrArg e₁ hx.symm).trans (he (eS x)))

end WP.AlgebraicGeometry.ProjectiveH1
