import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicUniformTwoOpenVanishing
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteRelativeLineSurjectiveSections
import Papers.WP.Proof.AlgebraicGeometry.ActualGroundUniversalSections
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Flat.EquationalCriterion

/-! The genuine stable logarithmic sections from degree two on are finite
projective and commute with arbitrary base change along a finite flat pencil. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.RelativeP1 WP.AlgebraicGeometry.AffineH1
open WP.AlgebraicGeometry.MarkedCurves WP.AlgebraicGeometry.CurveGenus
open scoped WP.Geometry.RelativeP1

namespace WP.AlgebraicGeometry.ProjectiveH1

private theorem restrictProjective (R D M : Type) [CommRing R] [CommRing D] [Algebra R D]
    [AddCommGroup M] [Module D M] [Module R M] [IsScalarTower R D M] [Module.Free R D]
    [Module.FinitePresentation D M] [Module.Flat D M] : Module.Projective R M := by
  let : Module.Projective D M := Module.Flat.projective_of_finitePresentation
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' D M
  obtain ⟨g, hg⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  refine Module.Projective.of_split (g.restrictScalars R) (f.restrictScalars R) ?_
  exact congrArg (fun u : M →ₗ[D] M => u.restrictScalars R) hg

private theorem splitKernel {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Projective R M] [Module.Projective R N]
    (f : M →ₗ[R] N) (h : Function.Surjective f) : Module.Projective R f.ker := by
  obtain ⟨g, hg⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr h)
  let k := (LinearMap.id - g.comp f).codRestrict f.ker (fun x => by
    change f (x - g (f x)) = 0
    rw [map_sub, show f (g (f x)) = f x from DFunLike.congr_fun hg (f x), sub_self])
  refine Module.Projective.of_split f.ker.subtype k ?_
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change x.val - g (f x.val) = x.val
  rw [show f x.val = 0 from x.property, map_zero, sub_zero]

variable {K R : Type} [Field K] [CommRing R] {ρ : Polynomial K →+* R}
    {Y : Scheme.{0}} (f : Y ⟶ Line K R ρ) (M : Y.Modules)

private abbrev F := (affineGroundModuleSheafFunctor (f ≫ toBase K R ρ)).obj M
private abbrev U (i : Bool) := f ⁻¹ᵁ (polynomialChart K R ρ i).opensRange

variable [IsFinite f] [Flat f] [LocallyOfFinitePresentation (f ≫ toBase K R ρ)]
    [M.IsQuasicoherent] {ι : Type} (O : ι → Y.Opens)
    (G : ∀ i, M.over (O i) ≅ SheafOfModules.unit (Y.ringCatSheaf.over (O i))) (hO : iSup O = ⊤)

set_option maxHeartbeats 1200000 in
-- The action of affine chart functions must induce the given structural R-action.
include G hO in
private theorem sectionChart {D : Type} [CommRing D] [Algebra R D] [Module.Free R D]
    (j : Spec (CommRingCat.of D) ⟶ Line K R ρ) [IsOpenImmersion j]
    (hj : j ≫ toBase K R ρ = Spec.algebraMap R D) :
    Module.Projective R ((F f M).obj.obj (op (f ⁻¹ᵁ j.opensRange))) := by
  let g := WP.Geometry.NonzeroProjectiveLine.lineStructureMorphism K
  let p := toBase K R ρ
  let : IsProper g := WP.Geometry.ProjectiveLineRigidity.lineStructure_proper K
  let : IsProper p := inferInstanceAs (IsProper (pullback.snd g (basePoint K R ρ)))
  let e := affineImageSectionsIso j
  let A := Γ(Line K R ρ, j.opensRange)
  let N := (F f M).obj.obj (op (f ⁻¹ᵁ j.opensRange))
  let : Algebra R A := (affineGroundConstants p j.opensRange).hom.toAlgebra
  let : Module A N := Module.compHom Γ(M, f ⁻¹ᵁ j.opensRange) (f.app j.opensRange).hom
  have ht : (j ≫ p).appLE ⊤ ⊤ (by simp) = (j ≫ p).appTop := by
    change (j ≫ p).appTop ≫ (Spec (CommRingCat.of D)).presheaf.map (𝟙 (op ⊤)) = _
    rw [(Spec (CommRingCat.of D)).presheaf.map_id (op ⊤), Category.comp_id]
  have h : affineGroundConstants p j.opensRange ≫ e.hom = CommRingCat.ofHom (algebraMap R D) := by
    dsimp only [e, affineImageSectionsIso, Iso.trans_hom, Iso.symm_hom]
    rw [imageSections_inv, affineGroundConstants, Category.assoc,
      ← Category.assoc _ _ (Scheme.ΓSpecIso _).hom, Scheme.Hom.appLE_comp_appLE, ht,
      show j ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R D)) from hj,
      Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  let b : A ≃ₐ[R] D :=
    AlgEquiv.ofRingEquiv (f := e.commRingCatIsoToRingEquiv)
      (fun r => ConcreteCategory.congr_hom h r)
  let : Module.Free R A := Module.Free.of_equiv b.symm.toLinearEquiv
  have hf : affineGroundConstants p j.opensRange ≫ f.app j.opensRange =
      affineGroundConstants (f ≫ p) (f ⁻¹ᵁ j.opensRange) := by
    unfold affineGroundConstants
    rw [Category.assoc, f.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
  let : IsScalarTower R A N := ⟨fun r t x => by
    change f.app j.opensRange (affineGroundConstants p j.opensRange r * t) •
      (show Γ(M, f ⁻¹ᵁ j.opensRange) from x) = _
    rw [map_mul, mul_smul, ← CommRingCat.comp_apply, hf, affineGroundModuleSheafFunctor_smul]
    rfl⟩
  let : Module.FinitePresentation A N := actualFiniteFramedModule_affineSections_finitePresentation
    f p M O G hO _ (isAffineOpen_opensRange j)
  let : Module.Flat A N := actualFiniteFlatFramedModule_affineSections_flat
    f M O G hO _ (isAffineOpen_opensRange j)
  exact restrictProjective R A N

include G hO in
/-- Both finiteness and projectivity hold on the original, possibly nonnoetherian,
affine base. The two polynomial charts and the common Laurent chart are free over it. -/
private theorem pencilGlobalSections_finite_projective
    (hd : Function.Surjective (actualTwoOpenDifference (F f M) (U f))) :
    Module.Finite R ((F f M).obj.obj (op ⊤)) ∧ Module.Projective R ((F f M).obj.obj (op ⊤)) := by
  have hU : iSup (U f) = ⊤ := f.iSup_preimage_eq_top (twoChartCover K R ρ).iSup_opensRange
  let chartProjective (b : Bool) : Module.Projective R ((F f M).obj.obj (op (U f b))) :=
    sectionChart f M O G hO (polynomialChart K R ρ b) (polynomialChart_ground K R ρ b)
  let : Module.Projective R ((F f M).obj.obj (op (U f false ⊓ U f true))) := by
    have hw : U f false ⊓ U f true = f ⁻¹ᵁ (laurentOverlap ρ).opensRange := by
      unfold U
      rw [← f.preimage_inf, laurentOverlap_range]
    rw [hw]
    refine sectionChart f M O G hO (laurentOverlap ρ) ?_
    rw [laurentOverlap, Category.assoc, polynomialChart_ground, overlap_ground]
  let d := actualTwoOpenDifference (F f M) (U f)
  let _ : Module.Projective R ((F f M).obj.obj (op (U f false))) := chartProjective false
  let _ : Module.Projective R ((F f M).obj.obj (op (U f true))) := chartProjective true
  let : Module.Projective R d.ker := splitKernel d hd
  let E := actualTwoOpenTopSectionsEquivKernel (F f M) (U f) hU
  exact ⟨actualFiniteRelativeLine_globalSections_finite_of_surjective f M O G hO hd,
    Module.Projective.of_equiv E.symm⟩

end WP.AlgebraicGeometry.ProjectiveH1

end

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.RelativeP1 WP.AlgebraicGeometry.AffineH1
open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.ProjectiveH1
open scoped WP.Geometry.RelativeP1

namespace WP.AlgebraicGeometry.MarkedCurves.FinitePencil

variable {R : Type} [CommRing R] {g n : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
    (A : ActualStableLogarithmicFiniteFramesArbitraryBase F)

private abbrev X := F.prestable.curve
private abbrev q := F.prestable.projection
private abbrev O (i : Fin A.size) := (A.opens i).val
private abbrev u (i j : Fin A.size) : Γ(X F, O F A i ⊓ O F A j) :=
  actualOpenFrameTransition (O F A) A.frame i j
private abbrev M (d : ℕ) := actualZariskiGluedLine (O F A) (fun i j => u F A i j ^ d)
private abbrev sheafOf (d : ℕ) := (affineGroundModuleSheafFunctor (q F)).obj (M F A d)
private abbrev V (d : ℕ) := (sheafOf F A d).obj.obj (op ⊤)

private def frame (d : ℕ) (i : Fin A.size) :
    (M F A d).over (O F A i) ≅ SheafOfModules.unit ((X F).ringCatSheaf.over (O F A i)) := by
  refine actualZariskiGluedLine_overFrame (O F A) (fun a b => u F A a b ^ d) ?_ ?_ i
  · intro a
    rw [map_pow, actualOpenFrameTransition_diagonal (O F A) A.frame a, one_pow]
  · intro a b c
    dsimp only
    rw [map_pow, map_pow, map_pow, ← mul_pow,
      actualOpenFrameTransition_cocycle (O F A) A.frame a b c inf_le_left
        (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right)]

private abbrev universal (d : ℕ) : Prop :=
  Module.Finite R (V F A d) ∧ Module.Projective R (V F A d) ∧
    ∀ (T : Type) [CommRing T] [Algebra R T] (Y : Scheme.{0})
      (f : Y ⟶ X F) (p : Y ⟶ Spec (CommRingCat.of T))
      (H : IsPullback f p (q F) (Spec.algebraMap R T))
      (N : Y.Modules) (e : (Scheme.Modules.pullback f).obj (M F A d) ≅ N),
      Function.Bijective (actualGroundPullbackSectionTensor (q F) p f H.w (M F A d) N e.hom ⊤)

set_option maxHeartbeats 1550000 in
-- Both finiteness and tensor comparison use the same two affine opens.
private theorem universalOfDifference (d : ℕ) {ρ : Polynomial ℂ →+* R}
    (f : X F ⟶ Line ℂ R ρ) [IsFinite f] (hf : f ≫ toBase ℂ R ρ = q F)
    [Flat f]
    (hd : Function.Surjective (actualTwoOpenDifference (sheafOf F A d)
      (fun i => f ⁻¹ᵁ (polynomialChart ℂ R ρ i).opensRange))) : universal F A d := by
  let : Flat (q F) := F.prestable.flat
  let : LocallyOfFinitePresentation (f ≫ toBase ℂ R ρ) := by rw [hf]; exact F.prestable.lfp
  let : (M F A d).IsLocallyFree :=
    actualZariskiLinePower_locallyFree (O F A) A.frame A.covers d
  let U := fun i => f ⁻¹ᵁ (polynomialChart ℂ R ρ i).opensRange
  have hp : Module.Finite R (V F A d) ∧ Module.Projective R (V F A d) := by
    unfold V sheafOf
    unfold sheafOf at hd
    rw [← hf] at hd ⊢
    exact pencilGlobalSections_finite_projective f (M F A d)
      (O F A) (frame F A d) A.covers hd
  refine ⟨hp.1, hp.2, ?_⟩
  intro T _ _ Y a p H N e
  have hc : iSup U = ⊤ := f.iSup_preimage_eq_top (twoChartCover ℂ R ρ).iSup_opensRange
  have ha (i) : IsAffineOpen (U i) := (isAffineOpen_opensRange (polynomialChart ℂ R ρ i)).preimage f
  have hw : IsAffineOpen (U false ⊓ U true) := by
    unfold U
    rw [← f.preimage_inf, ← laurentOverlap_range]
    exact (isAffineOpen_opensRange (laurentOverlap ρ)).preimage f
  let W := sheafOf F A d
  let : Module.Flat R (W.obj.obj (op (U false ⊓ U true))) :=
    actualGroundAffineFramedModule_flat (q F) (M F A d) (O F A) (frame F A d) A.covers _ hw
  let : Subsingleton (W.obj.obj (op (U false ⊓ U true)) ⧸ (actualTwoOpenDifference W U).range) :=
    Submodule.Quotient.subsingleton_iff.mpr (LinearMap.range_eq_top.mpr hd)
  exact actualGroundPullbackTopSectionsTensor_bijective_of_projectiveCokernel
    H (M F A d) N e.hom U hc ha hw

set_option maxHeartbeats 1900000 in
-- Apply the proven uniform vanishing to the actual inverse images of the pencil charts.
/-- On the actual affine base of a finite flat pencil, original logarithmic power
sections are finite projective and commute with every affine base change from degree two. -/
theorem actualStableFiniteFlatPencil_uniformLogarithmicSections [Algebra ℚ R]
    (hRange : 2 < 2 * g + n) (d : ℕ) (hd : 2 ≤ d)
    {ρ : Polynomial ℂ →+* R} (f : X F ⟶ Line ℂ R ρ) [IsFinite f] [Flat f]
    (hf : f ≫ toBase ℂ R ρ = q F) : universal F A d :=
  universalOfDifference F A d f hf
    (actualStableFinitePencil_twoOpenDifference_surjective_ge_two F A hRange d hd f hf)

end WP.AlgebraicGeometry.MarkedCurves.FinitePencil

end
