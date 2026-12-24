import Papers.WP.Proof.AlgebraicGeometry.ActualLaurentRelationWindow
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteAffineFramedPresentation
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteRelativeProjectiveLineLaurentDifference
import Papers.WP.Proof.AlgebraicGeometry.ActualTwoOpenGlobalSectionsBaseChange

/-! Finite generation of the sections of the given framed module by
cutting off both Laurent tails of the actual affine relations. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.RelativeP1 WP.AlgebraicGeometry.AffineH1
open WP.AlgebraicGeometry.MarkedCurves WP.AlgebraicGeometry.CurveGenus
open scoped WP.Geometry.RelativeP1

namespace WP.AlgebraicGeometry.ProjectiveH1

variable {K R : Type} [Field K] [CommRing R] {ρ : Polynomial K →+* R}
  {Y : Scheme.{0}} (f : Y ⟶ Line K R ρ) (M : Y.Modules)

private abbrev F := (affineGroundModuleSheafFunctor (f ≫ toBase K R ρ)).obj M
private abbrev P (b : Bool) := (polynomialChart K R ρ b).opensRange
private abbrev U (b : Bool) := f ⁻¹ᵁ P (ρ := ρ) b
private abbrev L (ρ : Polynomial K →+* R) := (laurentOverlap ρ).opensRange
private abbrev W := f ⁻¹ᵁ L ρ
private abbrev A (b : Bool) : Type := (F f M).obj.obj (op (U f b))
private abbrev B : Type := (F f M).obj.obj (op (W f))

private theorem chartOverlap : U f false ⊓ U f true = W f := by
  unfold U W L P
  rw [← f.preimage_inf, laurentOverlap_range]

private def axis : ∀ b, A f M b →ₗ[R] A f M false × A f M true
  | false => (LinearMap.inl R _ _).comp (-LinearMap.id)
  | true => LinearMap.inr R _ _

private def toOverlap :=
  ((F f M).obj.mapIso (eqToIso (chartOverlap f).symm).op).toLinearEquiv

private def diff := (toOverlap f M).toLinearMap.comp (actualTwoOpenDifference (F f M) (U f))

private theorem diff_axis (b : Bool) (x : A f M b) :
    diff f M (axis f M b x) = actualFiniteRelativeLineChartRestriction f M b x := by
  have h (a : A f M false) (c : A f M true) :
      diff f M (a, c) = actualFiniteRelativeLineChartRestriction f M true c -
        actualFiniteRelativeLineChartRestriction f M false a := by
    change (F f M).obj.map (eqToHom (chartOverlap f).symm).op
      ((F f M).obj.map (homOfLE inf_le_right).op c -
        (F f M).obj.map (homOfLE inf_le_left).op a) = _
    rw [map_sub]
    congr 1 <;> rw [← ConcreteCategory.comp_apply, ← Functor.map_comp] <;> rfl
  cases b
  · change diff f M (-x, 0) = _
    rw [h, map_zero, map_neg, zero_sub, neg_neg]
  · change diff f M (0, x) = _
    rw [h, map_zero, sub_zero]

variable {D : Type} [CommRing D] (j : Spec (CommRingCat.of D) ⟶ Line K R ρ)
  [IsOpenImmersion j]

private abbrev coeff : D →+* Γ(Y, f ⁻¹ᵁ j.opensRange) :=
  (f.app j.opensRange).hom.comp (affineImageSectionsIso j).commRingCatIsoToRingEquiv.symm.toRingHom

private abbrev act :
    Module D ((F f M).obj.obj (op (f ⁻¹ᵁ j.opensRange))) :=
  Module.compHom Γ(M, f ⁻¹ᵁ j.opensRange) (coeff f j)

set_option maxHeartbeats 1000000 in
-- The scalars on a polynomial or Laurent frame must agree with the original affine ground.
private theorem tower [Algebra R D]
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
private theorem presentation [IsFinite f] [LocallyOfFinitePresentation (f ≫ toBase K R ρ)]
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

private theorem overlap_pow (b : Bool) (n : ℕ) :
    overlapRingMap R b ((Polynomial.X : Polynomial R) ^ n) =
      LaurentPolynomial.T (if b then (n : ℤ) else -(n : ℤ)) := by
  rw [map_pow, overlapRingMap_X]
  cases b <;> simp [LaurentPolynomial.T_pow]

set_option maxHeartbeats 2100000 in
-- Retain both actual restriction maps, with the signed polynomial and Laurent actions.
/-- A surjective difference on the two inverse-image charts of a finite projection
gives a finite module of global sections over an arbitrary ground ring. -/
theorem actualFiniteRelativeLine_globalSections_finite_of_surjective
    [IsFinite f] [LocallyOfFinitePresentation (f ≫ toBase K R ρ)] [M.IsQuasicoherent]
    {ι : Type} (O : ι → Y.Opens)
    (G : ∀ i, M.over (O i) ≅ SheafOfModules.unit (Y.ringCatSheaf.over (O i)))
    (hO : iSup O = ⊤) (hd : Function.Surjective (actualTwoOpenDifference
      ((affineGroundModuleSheafFunctor (f ≫ toBase K R ρ)).obj M)
      (fun b => f ⁻¹ᵁ (polynomialChart K R ρ b).opensRange))) :
    Module.Finite R (((affineGroundModuleSheafFunctor (f ≫ toBase K R ρ)).obj M).obj.obj
      (op ⊤)) := by
  let (b : Bool) : Module (Polynomial R) (A f M b) := act f M (polynomialChart K R ρ b)
  let (b : Bool) : IsScalarTower R (Polynomial R) (A f M b) :=
    tower f M (polynomialChart K R ρ b) (polynomialChart_ground K R ρ b)
  let (b : Bool) : Module.FinitePresentation (Polynomial R) (A f M b) :=
    presentation f M (polynomialChart K R ρ b) O G hO
  let : Module (LaurentPolynomial R) (B f M) := act f M (laurentOverlap ρ)
  let : IsScalarTower R (LaurentPolynomial R) (B f M) := tower f M (laurentOverlap ρ) (by
    rw [laurentOverlap, Category.assoc, polynomialChart_ground, overlap_ground])
  let : Module.FinitePresentation (LaurentPolynomial R) (B f M) :=
    presentation f M (laurentOverlap ρ) O G hO
  have hp (b : Bool) :
      letI := Module.compHom Γ(M, U f b) (actualFiniteRelativeLineChartCoefficient f b)
      letI := Module.compHom Γ(M, W f)
        ((actualFiniteRelativeLineOverlapCoefficient f).comp (overlapRingMap R b))
      IsLocalizedModule.Away (Polynomial.X : Polynomial R)
        (actualFiniteRelativeLineChartRestriction f M b) :=
    actualFiniteRelativeLineChartRestriction_isLocalized f M b
  have he : Module.Finite R (diff f M).ker := by
    apply actualLaurentChartDifference_kernel_finite (A f M) (axis f M) (diff f M)
      ((toOverlap f M).surjective.comp hd)
    · rintro ⟨x, y⟩
      refine ⟨-x, y, ?_⟩
      change (x, y) = (- -x, (0 : A f M true)) + ((0 : A f M false), y)
      simp
    · intro b x
      rw [diff_axis, diff_axis]
      let c := actualFiniteRelativeLineOverlapCoefficient f
      let : Module (Polynomial R) Γ(M, U f b) :=
        Module.compHom _ (actualFiniteRelativeLineChartCoefficient f b)
      let : Module (Polynomial R) Γ(M, W f) := Module.compHom _ (c.comp (overlapRingMap R b))
      have h := (actualFiniteRelativeLineChartRestriction f M b).map_smul Polynomial.X x
      change _ = c (overlapRingMap R b Polynomial.X) •
        (show Γ(M, W f) from actualFiniteRelativeLineChartRestriction f M b x) at h
      rw [overlapRingMap_X] at h
      cases b <;> exact h
    · intro b y
      let c := actualFiniteRelativeLineOverlapCoefficient f
      let : Module (Polynomial R) Γ(M, U f b) :=
        Module.compHom _ (actualFiniteRelativeLineChartCoefficient f b)
      let : Module (Polynomial R) Γ(M, W f) := Module.compHom _ (c.comp (overlapRingMap R b))
      let := hp b
      obtain ⟨k, x, hx⟩ := IsLocalizedModule.Away.surj
        (actualFiniteRelativeLineChartRestriction f M b) Polynomial.X y
      refine ⟨k, x, ?_⟩
      rw [diff_axis]
      change c (overlapRingMap R b (Polynomial.X ^ k)) • (show Γ(M, W f) from y) = _ at hx
      rw [overlap_pow] at hx
      exact hx.symm
    · intro b x hx
      rw [diff_axis] at hx
      let : Module (Polynomial R) Γ(M, U f b) :=
        Module.compHom _ (actualFiniteRelativeLineChartCoefficient f b)
      let : Module (Polynomial R) Γ(M, W f) := Module.compHom _
        ((actualFiniteRelativeLineOverlapCoefficient f).comp (overlapRingMap R b))
      let := hp b
      let u := actualFiniteRelativeLineChartRestriction f M b
      obtain ⟨n, hn⟩ := IsLocalizedModule.Away.exists_of_eq (Polynomial.X : Polynomial R)
        (show u x = u 0 from hx.trans (map_zero u).symm)
      exact ⟨n, hn.trans (smul_zero _)⟩
  have hk : (diff f M).ker = (actualTwoOpenDifference (F f M) (U f)).ker := by
    ext z
    rw [LinearMap.mem_ker, LinearMap.mem_ker, diff, LinearMap.comp_apply]
    exact (toOverlap f M).map_eq_zero_iff
  rw [hk] at he
  have hU : iSup (U f) = ⊤ := f.iSup_preimage_eq_top (twoChartCover K R ρ).iSup_opensRange
  let E := actualTwoOpenTopSectionsEquivKernel (F f M) (U f) hU
  exact Module.Finite.of_surjective E.symm.toLinearMap E.symm.surjective

end WP.AlgebraicGeometry.ProjectiveH1
