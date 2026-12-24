import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteRelativeLineSurjectiveSections

/-! Polynomial and Laurent chart modules of a finite flat pencil over an arbitrary base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.RelativeP1 WP.AlgebraicGeometry.AffineH1
open WP.AlgebraicGeometry.MarkedCurves WP.AlgebraicGeometry.CurveGenus
open scoped WP.Geometry.RelativeP1

namespace WP.AlgebraicGeometry.ProjectiveH1.FinitePencil

variable {K R : Type} [Field K] [CommRing R] {ρ : Polynomial K →+* R}
  {Y : Scheme.{0}} (f : Y ⟶ Line K R ρ) (M : Y.Modules)

abbrev F := (affineGroundModuleSheafFunctor (f ≫ toBase K R ρ)).obj M
abbrev P (b : Bool) := (polynomialChart K R ρ b).opensRange
abbrev U (b : Bool) := f ⁻¹ᵁ P (ρ := ρ) b
abbrev L (ρ : Polynomial K →+* R) := (laurentOverlap ρ).opensRange
abbrev W := f ⁻¹ᵁ L ρ
abbrev A (b : Bool) : Type := (F f M).obj.obj (op (U f b))
abbrev B : Type := (F f M).obj.obj (op (W f))
variable {D : Type} [CommRing D] (j : Spec (CommRingCat.of D) ⟶ Line K R ρ)
  [IsOpenImmersion j]

abbrev coeff : D →+* Γ(Y, f ⁻¹ᵁ j.opensRange) :=
  (f.app j.opensRange).hom.comp (affineImageSectionsIso j).commRingCatIsoToRingEquiv.symm.toRingHom

abbrev act :
    Module D ((F f M).obj.obj (op (f ⁻¹ᵁ j.opensRange))) :=
  Module.compHom Γ(M, f ⁻¹ᵁ j.opensRange) (coeff f j)

set_option maxHeartbeats 1000000 in
-- The scalars on a polynomial or Laurent frame must agree with the original affine ground.
theorem tower [Algebra R D]
    (hj : j ≫ toBase K R ρ = Spec.map (CommRingCat.ofHom (algebraMap R D))) :
    letI := act f M j
    IsScalarTower R D ((F f M).obj.obj (op (f ⁻¹ᵁ j.opensRange))) := by
  let p := toBase K R ρ
  let e := affineImageSectionsIso j
  have ht : (j ≫ p).appLE ⊤ ⊤ (by simp) = (j ≫ p).appTop := by
    change (j ≫ p).appTop ≫ (Spec (CommRingCat.of D)).presheaf.map (𝟙 (op ⊤)) = _
    rw [(Spec (CommRingCat.of D)).presheaf.map_id (op ⊤), Category.comp_id]
  have h : affineGroundConstants p j.opensRange ≫ e.hom =
      CommRingCat.ofHom (algebraMap R D) := by
    dsimp only [e, affineImageSectionsIso, Iso.trans_hom, Iso.symm_hom]
    rw [imageSections_inv, affineGroundConstants, Category.assoc,
      ← Category.assoc _ _ (Scheme.ΓSpecIso _).hom, Scheme.Hom.appLE_comp_appLE, ht,
      show j ≫ p = _ from hj, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  have hf : affineGroundConstants p j.opensRange ≫ f.app j.opensRange =
      affineGroundConstants (f ≫ p) (f ⁻¹ᵁ j.opensRange) := by
    unfold affineGroundConstants
    rw [Category.assoc, f.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
  have ha (r : R) : coeff f j (algebraMap R D r) =
      affineGroundConstants (f ≫ p) (f ⁻¹ᵁ j.opensRange) r := by
    have he : affineGroundConstants p j.opensRange r = e.inv (algebraMap R D r) := by
      apply (ConcreteCategory.bijective_of_isIso e.hom).injective
      have hz := ConcreteCategory.congr_hom h r
      change e.hom (affineGroundConstants p j.opensRange r) = algebraMap R D r at hz
      rw [hz, ← ConcreteCategory.comp_apply, Iso.inv_hom_id, ConcreteCategory.id_apply]
    change f.app _ (e.inv (algebraMap R D r)) = _
    rw [← he, ← ConcreteCategory.comp_apply, hf]
  let := act f M j
  refine ⟨fun r t x => ?_⟩
  change coeff f j (r • t) • (show Γ(M, f ⁻¹ᵁ j.opensRange) from x) = _
  rw [Algebra.smul_def, map_mul, mul_smul, ha, affineGroundModuleSheafFunctor_smul]
  rfl

set_option maxHeartbeats 1000000 in
-- Compare the actual inverse image ring and its chosen coordinate algebra.
theorem presentation [IsFinite f] [LocallyOfFinitePresentation (f ≫ toBase K R ρ)]
    [M.IsQuasicoherent] {ι : Type} (O : ι → Y.Opens)
    (G : ∀ i, M.over (O i) ≅ SheafOfModules.unit (Y.ringCatSheaf.over (O i)))
    (hO : iSup O = ⊤) :
    letI := act f M j
    Module.FinitePresentation D ((F f M).obj.obj (op (f ⁻¹ᵁ j.opensRange))) := by
  let g := WP.Geometry.NonzeroProjectiveLine.lineStructureMorphism K
  let : IsProper g := WP.Geometry.ProjectiveLineRigidity.lineStructure_proper K
  let : IsProper (toBase K R ρ) := inferInstanceAs (IsProper (pullback.snd g (basePoint K R ρ)))
  let S := Γ(Line K R ρ, j.opensRange)
  let N := Γ(M, f ⁻¹ᵁ j.opensRange)
  let e := (affineImageSectionsIso j).commRingCatIsoToRingEquiv.symm
  let : Algebra D S := e.toRingHom.toAlgebra
  let : Module S N := Module.compHom N (f.app j.opensRange).hom
  let : Module D N := Module.compHom N (coeff f j)
  let : IsScalarTower D S N := ⟨fun r t x => by
    change f.app j.opensRange (r • t) • x =
      f.app j.opensRange (e r) • (f.app j.opensRange t • x)
    rw [Algebra.smul_def, show algebraMap D S r = e r from rfl, map_mul, mul_smul]⟩
  let : Module.FinitePresentation D S := Module.FinitePresentation.of_equiv
    (LinearEquiv.ofBijective (Algebra.linearMap D S) e.bijective)
  let : Module.FinitePresentation S N :=
    actualFiniteFramedModule_affineSections_finitePresentation f (toBase K R ρ) M O G hO _
      (isAffineOpen_opensRange j)
  exact Module.FinitePresentation.trans D N S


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

set_option maxHeartbeats 1400000 in
-- The finite-presentation hypothesis supplies the chart splitting without noetherianity.
theorem split [IsFinite f] [Flat f] [LocallyOfFinitePresentation (f ≫ toBase K R ρ)]
    [M.IsQuasicoherent] {ι : Type} (O : ι → Y.Opens)
    (G : ∀ i, M.over (O i) ≅ SheafOfModules.unit (Y.ringCatSheaf.over (O i)))
    (hO : iSup O = ⊤) (i : Bool) (r : A f M i →ₗ[R] B f M)
    (hr : ∀ x, r x = actualFiniteRelativeLineChartRestriction f M i x) :
    letI := act f M (polynomialChart K R ρ i)
    letI := act f M (laurentOverlap ρ)
    Nonempty (ActualLaurentChartSplit i r) := by
  let H := Polynomial R
  let Z := LaurentPolynomial R
  let C := Γ(M, U f i)
  let E := Γ(M, W f)
  let j := polynomialChart K R ρ i
  let l := laurentOverlap ρ
  let Q := Γ(Line K R ρ, j.opensRange)
  let e := (affineImageSectionsIso j).commRingCatIsoToRingEquiv.symm
  let : Algebra H Q := e.toRingHom.toAlgebra
  let : Module Q C := Module.compHom Γ(M, U f i) (f.app j.opensRange).hom
  let : Module H C := Module.compHom C (coeff f j)
  let : IsScalarTower H Q C := ⟨fun a b x => by
    change f.app j.opensRange (a • b) • x =
      f.app j.opensRange (e a) • (f.app j.opensRange b • x)
    rw [Algebra.smul_def, show algebraMap H Q a = e a from rfl, map_mul, mul_smul]⟩
  let : Module.Flat H Q := RingHom.Flat.of_bijective e.bijective
  let : Module.Flat Q C := actualFiniteFlatFramedModule_affineSections_flat
    f M O G hO _ (isAffineOpen_opensRange j)
  let : Module.Flat H C := Module.Flat.trans H Q C
  let : Module.FinitePresentation H C := presentation f M j O G hO
  let : Module.Projective H C := Module.Flat.projective_of_finitePresentation
  let : Algebra H Z := (overlapRingMap R i).toAlgebra
  let : Module Z E := Module.compHom E (coeff f l)
  let : Module H E := Module.compHom Γ(M, W f) ((coeff f l).comp (overlapRingMap R i))
  let : IsScalarTower H Z E := ⟨fun a b x => by
    change coeff f l (a • b) • x = coeff f l (overlapRingMap R i a) • (coeff f l b • x)
    rw [Algebra.smul_def, show algebraMap H Z a = overlapRingMap R i a from rfl,
      map_mul, mul_smul]⟩
  let : IsLocalization.Away (Polynomial.X : H) Z :=
    actualRelativeProjectiveLine_overlapRingMap_isLocalization i
  let : IsLocalizedModule.Away (Polynomial.X : H)
      (actualFiniteRelativeLineChartRestriction f M i) :=
    actualFiniteRelativeLineChartRestriction_isLocalized f M i
  obtain ⟨n, a, s, J, S, h₀, h₁, hj, hs⟩ :=
    actualFiniteProjectiveChart_exists_localizedSplit (L := Z)
      (Submonoid.powers (Polynomial.X : H)) (actualFiniteRelativeLineChartRestriction f M i)
  let _ : Module (Polynomial R) (A f M i) := act f M j
  let _ : Module (LaurentPolynomial R) (B f M) := act f M l
  refine ⟨⟨n, a, s, J, S, h₀, h₁, ?_, ?_⟩⟩
  · intro x
    rw [hr,polynomialChartRestriction_overlapRing]
    exact hj x
  · intro x
    rw [hr,polynomialChartRestriction_overlapRing]
    exact hs x

end WP.AlgebraicGeometry.ProjectiveH1.FinitePencil
