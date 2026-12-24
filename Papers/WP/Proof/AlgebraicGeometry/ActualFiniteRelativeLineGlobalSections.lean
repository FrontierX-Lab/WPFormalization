import Papers.WP.Proof.AlgebraicGeometry.ActualPolynomialChartSectionBound
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteRelativeProjectiveLineLaurentDifference

/-! Ground finiteness of global sections over a Noetherian base by the two
original reciprocal charts of a finite projection. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Polynomial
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
  rw [W, laurentOverlap_range]
  cases i
  · exact inf_le_left
  · exact inf_le_right

private abbrev charts (f : Y ⟶ Line K R ρ) (i : Bool) := f ⁻¹ᵁ O ρ i

private abbrev chartModule (f : Y ⟶ Line K R ρ) (M : Y.Modules) (i : Bool) :=
  Γ(M, charts f i)

private abbrev groundSheaf (f : Y ⟶ Line K R ρ) (M : Y.Modules) :=
  (affineGroundModuleSheafFunctor (f ≫ toBase K R ρ)).obj M

private abbrev chartGroundModule (f : Y ⟶ Line K R ρ) (M : Y.Modules) (i : Bool) :
    Module R (chartModule f M i) :=
  Module.compHom _ ((actualFiniteRelativeLineChartCoefficient f i).comp Polynomial.C)

private abbrev moduleRes (f : Y ⟶ Line K R ρ) (M : Y.Modules) (i : Bool) :=
  openModuleRestriction M (f.preimage_mono (hW (ρ := ρ) i))

set_option maxHeartbeats 850000 in
-- Retain the polynomial coefficient action through both original affine ring isomorphisms.
private theorem chart_finite (f : Y ⟶ Line K R ρ) [IsFinite f]
    (M : Y.Modules) [M.IsQuasicoherent] {ι : Type} (V : ι → Y.Opens)
    (F : ∀ i, M.over (V i) ≅ SheafOfModules.unit (Y.ringCatSheaf.over (V i)))
    (hV : iSup V = ⊤) (i : Bool) :
    letI := Module.compHom (chartModule f M i) (actualFiniteRelativeLineChartCoefficient f i)
    Module.Finite (Polynomial R) (chartModule f M i) := by
  let U := O ρ i
  let A := Γ(Line K R ρ, U)
  let B := chartModule f M i
  let e := (affineImageSectionsIso (polynomialChart K R ρ i)).commRingCatIsoToRingEquiv
  let a := e.symm.toRingHom
  let : Algebra (Polynomial R) A := a.toAlgebra
  let : Module A B := Module.compHom B (f.app U).hom
  let : Module (Polynomial R) B :=
    Module.compHom B (actualFiniteRelativeLineChartCoefficient f i)
  let : IsScalarTower (Polynomial R) A B :=
    ⟨fun k a₀ x => by
      change f.app U (k • a₀) • x = f.app U (a k) • (f.app U a₀ • x)
      rw [Algebra.smul_def, show algebraMap (Polynomial R) A k = a k from rfl,
        map_mul, mul_smul]⟩
  let : Module.Finite (Polynomial R) A := e.symm.finite
  let : Module.Finite A B := actualFiniteFramedModule_affineSections_finite f M V F hV U
    (isAffineOpen_opensRange (polynomialChart K R ρ i))
  exact Module.Finite.trans A B

private theorem restrict_polynomial (f : Y ⟶ Line K R ρ) (M : Y.Modules)
    (i : Bool) (a : Polynomial R) (x : chartModule f M i) :
    moduleRes f M i (actualFiniteRelativeLineChartCoefficient f i a • x) =
      actualFiniteRelativeLineOverlapCoefficient f (overlapRingMap R i a) •
        moduleRes f M i x := by
  let : Module (Polynomial R) (chartModule f M i) :=
    Module.compHom _ (actualFiniteRelativeLineChartCoefficient f i)
  let : Module (Polynomial R) Γ(M, f ⁻¹ᵁ W ρ) :=
    Module.compHom _ ((actualFiniteRelativeLineOverlapCoefficient f).comp (overlapRingMap R i))
  exact (actualFiniteRelativeLineChartRestriction f M i).map_smul a x

private theorem overlap_coordinate_inverse (R : Type) [CommRing R] (i : Bool) :
    overlapRingMap R i X * overlapRingMap R (!i) X = 1 := by
  rw [overlapRingMap_X, overlapRingMap_X]
  cases i
  · change (LaurentPolynomial.T (-1) : LaurentPolynomial R) * LaurentPolynomial.T 1 = 1
    rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]
  · change (LaurentPolynomial.T 1 : LaurentPolynomial R) * LaurentPolynomial.T (-1) = 1
    rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]

set_option maxHeartbeats 1700000 in
-- Keep the two opposite polynomial actions on the same original overlap distinct.
private theorem chart_section_bound [IsNoetherianRing R] (f : Y ⟶ Line K R ρ) [IsFinite f]
    (M : Y.Modules) [M.IsQuasicoherent] {ι : Type} (V : ι → Y.Opens)
    (F : ∀ i, M.over (V i) ≅ SheafOfModules.unit (Y.ringCatSheaf.over (V i)))
    (hV : iSup V = ⊤) (i : Bool) :
    letI := chartGroundModule f M i
    ∃ L : Submodule R (chartModule f M i), L.FG ∧
      ∀ x y, moduleRes f M i x = moduleRes f M (!i) y → x ∈ L := by
  let A (j : Bool) := chartModule f M j
  let c (j : Bool) := actualFiniteRelativeLineChartCoefficient f j
  let B := Γ(M, f ⁻¹ᵁ W ρ)
  let d := actualFiniteRelativeLineOverlapCoefficient f
  let (j : Bool) : Module R (A j) := chartGroundModule f M j
  let (j : Bool) : Module (Polynomial R) (A j) := Module.compHom _ (c j)
  let (j : Bool) : IsScalarTower R (Polynomial R) (A j) :=
    ⟨fun a b x => by
      change c j (a • b) • x = c j (Polynomial.C a) • (c j b • x)
      rw [Algebra.smul_def, Polynomial.algebraMap_eq, map_mul, mul_smul]⟩
  let (j : Bool) : Module.Finite (Polynomial R) (A j) := chart_finite f M V F hV j
  let : Module (Polynomial R) B := Module.compHom B (d.comp (overlapRingMap R i))
  let φ := actualFiniteRelativeLineChartRestriction f M i
  let : IsLocalizedModule.Away (X : Polynomial R) φ :=
    actualFiniteRelativeLineChartRestriction_isLocalized f M i
  let ψ := (moduleRes f M (!i)).toAddMonoidHom
  apply actualPolynomialChart_matching_fg_bound (R := R) φ ψ
  · intro r y
    change moduleRes f M (!i) (c (!i) (Polynomial.C r) • y) =
      d (overlapRingMap R i (Polynomial.C r)) • moduleRes f M (!i) y
    rw [show c (!i) = actualFiniteRelativeLineChartCoefficient f (!i) from rfl,
      restrict_polynomial, overlapRingMap_C, overlapRingMap_C]
  · intro y
    change d (overlapRingMap R i X) • moduleRes f M (!i) (c (!i) X • y) =
      moduleRes f M (!i) y
    rw [show c (!i) = actualFiniteRelativeLineChartCoefficient f (!i) from rfl,
      restrict_polynomial, ← mul_smul, ← map_mul, overlap_coordinate_inverse, map_one, one_smul]

set_option maxHeartbeats 900000 in
-- Read the original affine ground constants in the coordinate ring of the chart.
private theorem chartGroundConstants (f : Y ⟶ Line K R ρ) (i : Bool) (a : R) :
    affineGroundConstants (f ≫ toBase K R ρ) (charts f i) a =
      actualFiniteRelativeLineChartCoefficient f i (Polynomial.C a) := by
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
  change a • x = actualFiniteRelativeLineChartCoefficient f i (Polynomial.C a) •
    (show chartModule f M i from x)
  rw [affineGroundModuleSheafFunctor_smul, chartGroundConstants]

set_option maxHeartbeats 1800000 in
-- Both restriction maps retain the original top-section scalars and framed module.
/-- A finite projection to the relative line over a Noetherian ground gives a
finite module of global sections for every quasi-coherent line with actual frames. -/
theorem actualFiniteRelativeProjectiveLine_framedModule_globalSections_finite
    [IsNoetherianRing R] (f : Y ⟶ Line K R ρ) [IsFinite f]
    (M : Y.Modules) [M.IsQuasicoherent] {ι : Type} (U : ι → Y.Opens)
    (F : ∀ i, M.over (U i) ≅ SheafOfModules.unit (Y.ringCatSheaf.over (U i)))
    (hU : iSup U = ⊤) :
    Module.Finite R (((affineGroundModuleSheafFunctor (f ≫ toBase K R ρ)).obj M).obj.obj
      (op ⊤)) := by
  let (i : Bool) : Module R (chartModule f M i) := chartGroundModule f M i
  have cover : iSup (charts f) = ⊤ := f.iSup_preimage_eq_top (twoChartCover K R ρ).iSup_opensRange
  let res (i : Bool) : (groundSheaf f M).obj.obj (op ⊤) →ₗ[R] chartModule f M i :=
    (chartGroundEquiv f M i).toLinearMap.comp
      ((groundSheaf f M).obj.map (homOfLE (show charts f i ≤ ⊤ from le_top)).op).hom
  choose L hL bound using chart_section_bound f M U F hU
  let (i : Bool) : Module.Finite R (L i) := Module.Finite.of_fg (hL i)
  have h (i : Bool) (z : (groundSheaf f M).obj.obj (op ⊤)) : res i z ∈ L i := by
    apply bound i _ (res (!i) z)
    let x : Γ(M, ⊤) := z
    change moduleRes f M i (openModuleRestriction M (show charts f i ≤ ⊤ from le_top) x) =
      moduleRes f M (!i) (openModuleRestriction M (show charts f (!i) ≤ ⊤ from le_top) x)
    unfold moduleRes
    rw [← openModuleRestriction_trans, ← openModuleRestriction_trans]
  let u (i : Bool) := (res i).codRestrict (L i) (h i)
  apply Module.Finite.of_injective ((u false).prod (u true))
  intro x y he
  apply (groundSheaf f M).eq_of_locally_eq' (charts f) ⊤
    (fun i => homOfLE (show charts f i ≤ ⊤ from le_top)) cover.ge
  intro i
  cases i
  · exact (chartGroundEquiv f M false).injective (congrArg Subtype.val (congrArg Prod.fst he))
  · exact (chartGroundEquiv f M true).injective (congrArg Subtype.val (congrArg Prod.snd he))

end WP.AlgebraicGeometry.ProjectiveH1
