import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteRelativeLineUniversalSections
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneSectionRingTotalIso

/-! The original framed power has flat sections commuting with arbitrary
scalar extension once its faithfully flat finite-line model has the residue vanishing. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Polynomial
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1 WP.Geometry.RelativeP1
open scoped WP.Geometry.RelativeP1 TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable {R : Type} [CommRing R]
    {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of R))
    {L : X.Modules} {ι : Type} (O : ι → X.Opens)
    (A : ∀ i, L.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))

private abbrev c (i j : ι) : Γ(X, O i ⊓ O j) := actualOpenFrameTransition O A i j
private abbrev power (d : ℕ) := actualZariskiGluedLine O (fun i j => c O A i j ^ d)
private abbrev res {U V : X.Opens} (h : V ≤ U) := (X.presheaf.map (homOfLE h).op).hom

private theorem powerDiag (d : ℕ) (i : ι) :
    res (show O i ≤ O i ⊓ O i from le_inf le_rfl le_rfl) (c O A i i ^ d) = 1 := by
  rw [map_pow, actualOpenFrameTransition_diagonal O A i, one_pow]

private theorem powerCocycle (d : ℕ) (i j l : ι) :
    let W := O i ⊓ (O j ⊓ O l)
    res (show W ≤ O i ⊓ O j from le_inf inf_le_left (inf_le_right.trans inf_le_left))
        (c O A i j ^ d) * res (show W ≤ O j ⊓ O l from inf_le_right) (c O A j l ^ d) =
      res (show W ≤ O i ⊓ O l from le_inf inf_le_left (inf_le_right.trans inf_le_right))
        (c O A i l ^ d) := by
  dsimp only
  rw [map_pow, map_pow, map_pow, ← mul_pow,
    actualOpenFrameTransition_cocycle O A i j l inf_le_left
      (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right)]

private theorem powerPullback_quasicoherent (hO : iSup O = ⊤) (d : ℕ)
    {Y : Scheme.{0}} (a : Y ⟶ X) :
    ((Scheme.Modules.pullback a).obj (power O A d)).IsQuasicoherent := by
  let W (i : ι) := a ⁻¹ᵁ O i
  let E := actualRankOneFrame_pullback O A a (Iso.refl _) hO
  let w := actualZariskiGluedLine_restrictTransition O (c O A) a
  let N := actualZariskiGluedLine W (fun i j => w i j ^ d)
  have hw : (fun i j => (actualOpenFrameTransition W E i j).val) = w :=
    actualRankOneFrame_pullback_transition O A a (Iso.refl _) hO
  let _ : N.IsLocallyFree := by
    unfold N
    rw [← hw]
    exact actualZariskiLinePower_locallyFree W E (a.iSup_preimage_eq_top hO) d
  let e := actualZariskiLinePower_pullbackIso O A a hO d
  exact (SheafOfModules.isQuasicoherent _).prop_of_iso e.symm (inferInstance : N.IsQuasicoherent)

variable {T : Type} [CommRing T] [Algebra R T] [IsLocalRing T]

private abbrev v := pullback.fst q (Spec.algebraMap R T)
private abbrev q' := pullback.snd q (Spec.algebraMap R T)
private abbrev r := Spec.algebraMap T (IsLocalRing.ResidueField T)
private abbrev j := pullback.fst (q' (T := T) q) (r (T := T))
private abbrev Z := pullback (q' (T := T) q) (r (T := T))
private abbrev M (d : ℕ) := (Scheme.Modules.pullback (v (T := T) q)).obj (power O A d)

set_option maxRecDepth 4400 in
set_option maxHeartbeats 5300000 in
-- Descend the same canonical section map along the two affine Cartesian squares.
/-- Given native residue H¹ vanishing on a faithfully flat finite-line model,
sections of the same original power are flat and commute with arbitrary affine base change. -/
theorem actualRankOnePowerSections_universal_after_finiteLine
    [IsProper q] [Flat q] [Module.FaithfullyFlat R T] (hO : iSup O = ⊤) (d : ℕ)
    {ρ : Polynomial ℚ →+* T} (f : pullback q (Spec.algebraMap R T) ⟶ Line ℚ T ρ) [IsFinite f]
    (hf : f ≫ toBase ℚ T ρ = q' (T := T) q)
    (hH1 : let _ := structureHasExt (Z (T := T) q)
      Subsingleton (((SheafOfModules.toSheaf (Z (T := T) q).ringCatSheaf).obj
        ((Scheme.Modules.pullback (j (T := T) q)).obj (M (T := T) q O A d))).H 1))
    {B : Type} [CommRing B] [Algebra R B] {Y : Scheme.{0}} (a : Y ⟶ X)
    (p : Y ⟶ Spec (CommRingCat.of B)) (H : IsPullback a p q (Spec.algebraMap R B))
    (N : Y.Modules) (e : (Scheme.Modules.pullback a).obj (power O A d) ≅ N) :
    Module.Flat R (((affineGroundModuleSheafFunctor q).obj (power O A d)).obj.obj (op ⊤)) ∧
      Function.Bijective (actualGroundPullbackSectionTensor q p a H.w (power O A d) N e.hom ⊤) := by
  let L := power O A d
  let v₀ := v (T := T) q
  let q₁ := q' (T := T) q
  let j₀ := j (T := T) q
  let M₀ := M (T := T) q O A d
  let _ : L.IsLocallyFree := actualZariskiLinePower_locallyFree O A hO d
  let _ : M₀.IsQuasicoherent := powerPullback_quasicoherent O A hO d v₀
  let _ : N.IsQuasicoherent := (SheafOfModules.isQuasicoherent _).prop_of_iso e
    (powerPullback_quasicoherent O A hO d a)
  let W (i : ι) := v₀ ⁻¹ᵁ O i
  have hW : iSup W = ⊤ := v₀.iSup_preimage_eq_top hO
  let A₀ := actualZariskiGluedLine_overFrame O (fun i j => c O A i j ^ d)
    (powerDiag O A d) (powerCocycle O A d)
  let D := actualRankOneFrame_pullback O A₀ v₀ (Iso.refl M₀) hO
  let _ : Flat (f ≫ toBase ℚ T ρ) := by
    rw [hf]
    exact MorphismProperty.pullback_snd _ _ (inferInstance : Flat q)
  let _ := structureHasExt (Z (T := T) q)
  have Hc : IsPullback j₀ (pullback.snd q₁ (r (T := T)))
      (f ≫ toBase ℚ T ρ) (r (T := T)) := by
    rw [hf]
    exact IsPullback.of_hasPullback _ _
  let C := B ⊗[R] T
  let b := Spec.algebraMap T C
  let b' := Spec.algebraMap B C
  let u := pullback.fst q₁ b
  let p' := pullback.snd q₁ b
  let Hv := IsPullback.of_hasPullback q (Spec.algebraMap R T)
  let H₂ := IsPullback.of_hasPullback q₁ b
  have hsquare : IsPullback b' b (Spec.algebraMap R B) (Spec.algebraMap R T) :=
    isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct R B T)
  have HP : IsPullback (u ≫ v₀) p' q (b' ≫ Spec.algebraMap R B) := by
    rw [hsquare.w]
    exact H₂.paste_horiz Hv
  have hw : (u ≫ v₀) ≫ q = (p' ≫ b') ≫ Spec.algebraMap R B := by
    rw [HP.w, Category.assoc]
  let w := H.lift (u ≫ v₀) (p' ≫ b') hw
  have Hw : IsPullback w p' p b' := HP.of_right' H
  have h : u ≫ v₀ = w ≫ a := (H.lift_fst _ _ hw).symm
  let N' := (Scheme.Modules.pullback w).obj N
  let α : (Scheme.Modules.pullback u).obj M₀ ≅ N' :=
    (Scheme.Modules.pullbackComp u v₀).app L ≪≫ (Scheme.Modules.pullbackCongr h).app L ≪≫
      ((Scheme.Modules.pullbackComp w a).app L).symm ≪≫ (Scheme.Modules.pullback w).mapIso e
  let Y₀ := pullback q (Spec.algebraMap R T)
  let groundSheaf (q₀ : Y₀ ⟶ Spec (CommRingCat.of T)) :
      TopCat.Sheaf (ModuleCat T) (↑Y₀.toPresheafedSpace : TopCat) :=
    (affineGroundModuleSheafFunctor q₀).obj M₀
  let conclusion (q₀ : Y₀ ⟶ Spec (CommRingCat.of T)) : Prop :=
    ∀ H' : IsPullback u p' q₀ b,
      Module.Flat T ((groundSheaf q₀).presheaf.obj (op ⊤)) ∧
        Function.Bijective (actualGroundPullbackSectionTensor q₀ p' u H'.w M₀ N' α.hom ⊤)
  have hLine : conclusion (f ≫ toBase ℚ T ρ) := by
    intro H'
    exact actualFiniteRelativeProjectiveLine_framedModule_universalSections f M₀ W D hW Hc
      ((Scheme.Modules.pullback j₀).obj M₀) (𝟙 _) hH1 H' N' α.hom
  have hu : conclusion q₁ := Eq.mp (congrArg conclusion hf) hLine
  let V := actualGroundPullbackTopSectionsTensorEquiv_of_flat Hv L M₀ (𝟙 _)
  let _ : Module.Flat T (((affineGroundModuleSheafFunctor q₁).obj M₀).obj.obj (op ⊤)) :=
    (hu H₂).1
  let _ : QuasiCompact p := MorphismProperty.of_isPullback (P := @QuasiCompact) H inferInstance
  let _ : IsSeparated p := MorphismProperty.of_isPullback (P := @IsSeparated) H inferInstance
  refine ⟨(Module.Flat.iff_flat_tensorProduct R _ T).mp (Module.Flat.of_linearEquiv V), ?_⟩
  exact actualGroundPullbackTopSectionsTensor_bijective_of_faithfullyFlat_square
    H.w H₂.w Hv Hw h L N e (hu H₂).2

end WP.AlgebraicGeometry.MarkedCurves
