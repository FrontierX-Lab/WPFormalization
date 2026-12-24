import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteRelativeLineGlobalSections
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneFramePowers
import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeFibreRestrictIso
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-! Finite global functions on a proper ratio chart of a curve admitting a finite pencil. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1 WP.Geometry.RelativeP1
open WP.AlgebraicGeometry.CurveGenus
open WP.Geometry.NonzeroProjectiveLine
open scoped WP.Geometry.RelativeP1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K R A : Type} [Field K] [CommRing R] [CommRing A] [IsNoetherianRing A]
    {X V : Scheme.{0}}

private abbrev U (_ : Unit) : V.Opens := ⊤

private abbrev unitFrame (i : Unit) : (SheafOfModules.unit V.ringCatSheaf).over (U i) ≅
    SheafOfModules.unit (V.ringCatSheaf.over (U i)) := Iso.refl _

private theorem unit_quasicoherent : (SheafOfModules.unit V.ringCatSheaf).IsQuasicoherent := by
  let D (i j : Unit) : Γ(V, U i ⊓ U j) := (actualOpenFrameTransition U unitFrame i j).val
  have hU : iSup (U (V := V)) = ⊤ := iSup_const
  let : (actualZariskiGluedLine U D).IsLocallyFree := actualZariskiGluedLine_locallyFree U D
    (actualOpenFrameTransition_diagonal U unitFrame)
    (fun i j k => actualOpenFrameTransition_cocycle U unitFrame i j k inf_le_left
      (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right)) hU
  exact (SheafOfModules.isQuasicoherent _).prop_of_iso
    (actualRankOneCoordinatesIso U unitFrame hU).symm
    (inferInstance : (actualZariskiGluedLine U D).IsQuasicoherent)

/-- A finite map to the relative line gives finite global functions over its ground ring. -/
theorem actualFiniteRelativeLine_globalFunctions_finite {σ : Polynomial K →+* A}
    (e : V ⟶ Line K A σ) [IsFinite e] (g : V ⟶ Spec (CommRingCat.of A))
    (he : e ≫ toBase K A σ = g) : (affineGroundConstants g ⊤).hom.Finite := by
  let M := SheafOfModules.unit V.ringCatSheaf
  let : M.IsQuasicoherent := unit_quasicoherent
  have hU : iSup (U (V := V)) = ⊤ := iSup_const
  have h := actualFiniteRelativeProjectiveLine_framedModule_globalSections_finite
    e M U unitFrame hU
  rw [he] at h
  let : Module.Finite A (((affineGroundModuleSheafFunctor g).obj M).obj.obj (op ⊤)) := h
  let : Algebra A Γ(V, ⊤) := (affineGroundConstants g ⊤).hom.toAlgebra
  let E : (((affineGroundModuleSheafFunctor g).obj M).obj.obj (op ⊤)) ≃ₗ[A] Γ(V, ⊤) :=
    { AddEquiv.refl _ with
      map_smul' := fun a x => by
        change (a • x : ((affineGroundModuleSheafFunctor g).obj M).obj.obj (op ⊤)) =
          (affineGroundConstants g ⊤) a * (show Γ(V, ⊤) from x)
        exact affineGroundModuleSheafFunctor_smul g M ⊤ a x }
  exact RingHom.finite_algebraMap.mpr (Module.Finite.of_surjective E.toLinearMap E.surjective)

omit [IsNoetherianRing A] in
private theorem finitePencil_scalarChange (ρ : Polynomial K →+* R) (h : R →+* A)
    (f : X ⟶ Line K R ρ) [IsFinite f] :
    let b := Spec.map (CommRingCat.ofHom h)
    ∃ e : pullback (f ≫ toBase K R ρ) b ⟶ Line K A (h.comp ρ),
      IsFinite e ∧ e ≫ toBase K A (h.comp ρ) = pullback.snd (f ≫ toBase K R ρ) b := by
  intro b
  let p := toBase K R ρ
  let p' := toBase K A (h.comp ρ)
  have hb : b ≫ basePoint K R ρ = basePoint K A (h.comp ρ) := by
    rewrite [basePoint, basePoint, ← Spec.map_comp]
    rfl
  let c : Line K A (h.comp ρ) ⟶ Line K R ρ :=
    pullback.lift (toLine K A (h.comp ρ)) (p' ≫ b) (by
      rw [Category.assoc, hb]
      exact pullback.condition)
  have hc₁ : c ≫ toLine K R ρ = toLine K A (h.comp ρ) := pullback.lift_fst _ _ _
  have hc₂ : c ≫ p = p' ≫ b := pullback.lift_snd _ _ _
  have hOuter : IsPullback (c ≫ toLine K R ρ) p' (lineStructureMorphism K)
      (b ≫ basePoint K R ρ) := by
    rw [hc₁, hb]
    exact IsPullback.of_hasPullback _ _
  have H : IsPullback c p' p b := hOuter.of_right hc₂ (IsPullback.of_hasPullback _ _)
  let a := WP.AlgebraicGeometry.actualBaseChangedRelativeMap f p b
  let : IsFinite a := MorphismProperty.of_isPullback (P := @IsFinite)
    (WP.AlgebraicGeometry.isPullback_actualBaseChangedRelativeMap f p b).flip inferInstance
  refine ⟨a ≫ H.isoPullback.inv, inferInstance, ?_⟩
  rw [Category.assoc, H.isoPullback_inv_snd]
  exact WP.AlgebraicGeometry.actualBaseChangedRelativeMap_snd f p b

/-- A proper chart over its affine coefficient ring has finite global functions
when it maps monomorphically to the original curve admitting a finite pencil. -/
theorem actualProperMonoChart_globalFunctions_finite (ρ : Polynomial K →+* R) (h : R →+* A)
    (q : X ⟶ Spec (CommRingCat.of R)) [IsSeparated q]
    (f : X ⟶ Line K R ρ) [IsFinite f] (hf : f ≫ toBase K R ρ = q)
    (j : V ⟶ X) [Mono j] (g : V ⟶ Spec (CommRingCat.of A)) [IsProper g]
    (hj : j ≫ q = g ≫ Spec.map (CommRingCat.ofHom h)) :
    (affineGroundConstants g ⊤).hom.Finite := by
  let b := Spec.map (CommRingCat.ofHom h)
  let u : V ⟶ pullback q b := pullback.lift j g hj
  have hu₁ : u ≫ pullback.fst q b = j := pullback.lift_fst _ _ _
  have hu₂ : u ≫ pullback.snd q b = g := pullback.lift_snd _ _ _
  let : Mono u := by
    constructor
    intro W a c hac
    apply (cancel_mono j).mp
    rw [← hu₁, ← Category.assoc, ← Category.assoc, hac]
  let : IsSeparated (pullback.snd q b) := inferInstance
  let : IsProper (u ≫ pullback.snd q b) := hu₂.symm ▸ (inferInstance : IsProper g)
  let : IsClosedImmersion u := (IsClosedImmersion.iff_isProper_and_mono (f := u)).2
    ⟨IsProper.of_comp u (pullback.snd q b), inferInstance⟩
  obtain ⟨e, he, hover⟩ : ∃ e : pullback q b ⟶ Line K A (h.comp ρ),
      IsFinite e ∧ e ≫ toBase K A (h.comp ρ) = pullback.snd q b := by
    rw [← hf]
    exact finitePencil_scalarChange ρ h f
  let : IsFinite e := he
  have hg : (u ≫ e) ≫ toBase K A (h.comp ρ) = g := by
    rw [Category.assoc, hover, hu₂]
  exact actualFiniteRelativeLine_globalFunctions_finite (u ≫ e) g hg

/-- View the finite functions of a proper open chart as sections of the original curve. -/
theorem actualProperOpenChart_sections_finite (ρ : Polynomial K →+* R) (h : R →+* A)
    (q : X ⟶ Spec (CommRingCat.of R)) [IsSeparated q]
    (f : X ⟶ Line K R ρ) [IsFinite f] (hf : f ≫ toBase K R ρ = q)
    (W : X.Opens) (g : W.toScheme ⟶ Spec (CommRingCat.of A)) [IsProper g]
    (hW : W.ι ≫ q = g ≫ Spec.map (CommRingCat.ofHom h)) :
    (affineGroundConstants g ⊤ ≫ W.topIso.hom).hom.Finite := by
  rw [CommRingCat.hom_comp]
  exact (RingHom.Finite.of_surjective W.topIso.hom.hom
      W.topIso.commRingCatIsoToRingEquiv.surjective).comp
    (actualProperMonoChart_globalFunctions_finite ρ h q f hf W.ι g hW)

end WP.AlgebraicGeometry.MarkedCurves
