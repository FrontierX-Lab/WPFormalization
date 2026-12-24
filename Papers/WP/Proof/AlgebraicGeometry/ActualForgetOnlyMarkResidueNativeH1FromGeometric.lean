import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicArbitraryBaseProjFiniteRelative
import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedFibreCohomologyFieldChange
import Papers.WP.Proof.AlgebraicGeometry.ActualOrderedCechFaithfullyFlatDescent
import Papers.WP.Proof.AlgebraicGeometry.ActualIntegralFramedLinePowerHomVanishing

/-! Actual geometric Čech exactness implies native residue vanishing on the same original power. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Polynomial
open WP.AlgebraicGeometry WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.Geometry.Prestable WP.Geometry.RelativeP1
open scoped WP.Geometry.RelativeP1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] {g : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g 1)

private abbrev X := F.prestable.curve
private abbrev q := F.prestable.projection
private abbrev L := actualStableCanonicalModuleLine_arbitraryBase F

variable {m : ℕ} (O : Fin m → (X F).Opens)
    (A : ∀ i, (L F).over (O i) ≅ SheafOfModules.unit ((X F).ringCatSheaf.over (O i)))

private abbrev u (i j : Fin m) : Γ(X F, O i ⊓ O j) := actualOpenFrameTransition O A i j

private abbrev Q (d : ℕ) := actualZariskiGluedLine O (fun i j => u F O A i j ^ d)

variable {T : Type} [CommRing T] [IsLocalRing T] [Algebra R T]

private abbrev b := Spec.algebraMap R T
private abbrev t := Spec.algebraMap T (IsLocalRing.ResidueField T)
private abbrev G := cartesianStableFamily F (b (R := R) (T := T))
private abbrev v := pullback.fst (q F) (b (R := R) (T := T))
private abbrev j := pullback.fst (q (G (T := T) F)) (t (T := T))
private abbrev Z := pullback (q (G (T := T) F)) (t (T := T))

set_option maxRecDepth 5600 in
set_option maxHeartbeats 9200000 in
-- The same original frames are used on the ordinary and geometric residue fibres.
/-- Eventual Čech exactness after the algebraic closure of the intermediate
residue field gives native H¹ vanishing on the same original residue powers. -/
theorem actualForgetOnlyMarkCanonicalPower_residueNativeH1_of_geometricCech
    (hO : iSup O = ⊤) (hAff : ∀ i, IsAffineOpen (O i))
    (hGeom :
      let b := Spec.algebraMap R T
      let G := cartesianStableFamily F b
      let v := pullback.fst (q F) b
      let V (i : Fin m) := v ⁻¹ᵁ O i
      let β := actualStableCanonicalModuleLine_baseChangeIso_arbitraryBase F b
      let B := actualRankOneFrame_pullback O A v β hO
      let k := IsLocalRing.ResidueField T
      let h := Spec.algebraMap k (AlgebraicClosure k) ≫ Spec.algebraMap T k
      let j := pullback.fst (q G) h
      let U (i : Fin m) := j ⁻¹ᵁ V i
      ∃ n : ℕ, ∀ d : ℕ, n ≤ d → actualOrderedCechPositiveExact
        (actualFiniteOrderedCechComplex
          ((affineGroundModuleSheafFunctor (pullback.snd (q G) h)).obj
            (actualZariskiGluedLine U (fun i j' =>
              actualZariskiGluedLine_restrictTransition V (u G V B) j i j' ^ d))) U)) :
    ∃ n : ℕ, ∀ d : ℕ, n ≤ d →
      let _ := structureHasExt (Z (T := T) F)
      Subsingleton (((SheafOfModules.toSheaf (Z (T := T) F).ringCatSheaf).obj
        ((Scheme.Modules.pullback (j (T := T) F)).obj
          ((Scheme.Modules.pullback (v (T := T) F)).obj (Q F O A d)))).H 1) := by
  let _ : IsProper (q F) := F.prestable.proper
  let b := Spec.algebraMap R T
  let G := cartesianStableFamily F b
  let p := q G
  let v := pullback.fst (q F) b
  let k := IsLocalRing.ResidueField T
  let K := AlgebraicClosure k
  let t := Spec.algebraMap T k
  let l := Spec.algebraMap k K
  let h := l ≫ t
  let Z := pullback p t
  let r := pullback.snd p t
  let j := pullback.fst p t
  let e := actualFibreFieldProjection (L := K) p t
  let j' := pullback.fst p h
  let H := actualFibreFieldProjection_isPullback (L := K) p t
  let _ : IsAffineHom v := MorphismProperty.pullback_fst _ _ (inferInstance : IsAffineHom b)
  let _ : IsAffineHom j := MorphismProperty.pullback_fst _ _ (inferInstance : IsAffineHom t)
  let V (i : Fin m) := v ⁻¹ᵁ O i
  have hV : iSup V = ⊤ := v.iSup_preimage_eq_top hO
  have hAffV (i : Fin m) : IsAffineOpen (V i) := (hAff i).preimage v
  let β := actualStableCanonicalModuleLine_baseChangeIso_arbitraryBase F b
  let B := actualRankOneFrame_pullback O A v β hO
  let W (i : Fin m) := j ⁻¹ᵁ V i
  have hW : iSup W = ⊤ := j.iSup_preimage_eq_top hV
  have hAffW (i : Fin m) : IsAffineOpen (W i) := (hAffV i).preimage j
  have he : e ≫ j = j' := by
    change ((iteratedPullbackIso p t l).inv ≫ pullback.fst r l) ≫ pullback.fst p t = _
    rw [Category.assoc, ← iteratedPullbackIso_fst p t l, Iso.inv_hom_id_assoc]
  have hOp : (fun i => e ⁻¹ᵁ W i) = fun i => j' ⁻¹ᵁ V i := by
    funext i
    rw [show W i = j ⁻¹ᵁ V i from rfl, ← Scheme.Hom.comp_preimage, he]
  obtain ⟨a, ha⟩ := hGeom
  refine ⟨a, fun d hd => ?_⟩
  let P := actualZariskiGluedLine V (fun i j => u G V B i j ^ d)
  let M := (Scheme.Modules.pullback j).obj P
  let P' := actualZariskiGluedLine (fun i => j' ⁻¹ᵁ V i) (fun i k =>
    actualZariskiGluedLine_restrictTransition V (u G V B) j' i k ^ d)
  let J := (Scheme.Modules.pullback j).obj (L G)
  let B₀ := actualRankOneFrame_pullback V B j (Iso.refl J) hV
  let M₀ := actualZariskiGluedLine W
    (fun i k => (actualOpenFrameTransition W B₀ i k : Γ(Z, W i ⊓ W k)) ^ d)
  have hJ : (fun i k => (actualOpenFrameTransition W B₀ i k : Γ(Z, W i ⊓ W k))) =
      actualZariskiGluedLine_restrictTransition V (u G V B) j :=
    actualRankOneFrame_pullback_transition V B j (Iso.refl J) hV
  let C₀ : M ≅ M₀ := actualZariskiLinePower_pullbackIso V B j hV d ≪≫
    eqToIso (congrArg (fun w => actualZariskiGluedLine W (fun i k => w i k ^ d)) hJ.symm)
  let C₂ := actualZariskiLinePower_pullbackIso V B j' hV d
  let C₃ : (Scheme.Modules.pullback e).obj M ≅ P' :=
    (Scheme.Modules.pullbackComp e j).app P ≪≫
      (Scheme.Modules.pullbackCongr he).app P ≪≫ C₂
  let _ : M₀.IsLocallyFree := actualZariskiLinePower_locallyFree W B₀ hW d
  let _ : M.IsQuasicoherent := (SheafOfModules.isQuasicoherent _).prop_of_iso C₀.symm
    (inferInstance : M₀.IsQuasicoherent)
  let _ : IsProper p := G.prestable.proper
  let _ : IsProper r := inferInstanceAs (IsProper (pullback.snd p t))
  let _ : Z.IsSeparated := ⟨by rw [← terminal.comp_from r]; infer_instance⟩
  have hG : actualOrderedCechPositiveExact (actualFiniteOrderedCechComplex
      ((affineGroundModuleSheafFunctor (pullback.snd p h)).obj P') (fun i => e ⁻¹ᵁ W i)) := by
    rw [hOp]
    exact ha d hd
  have hClosed := actualGroundOrderedCechPositiveExact_of_faithfullyFlat H W M P' C₃.hom hAffW hG
  have hM := actualGroundAffineOrderedCechNativeH1_zero_of_positiveExact r M W hW hAffW hClosed
  let Q₀ := Q F O A d
  have hFrame : (fun i k => (actualOpenFrameTransition V B i k).val) =
      actualZariskiGluedLine_restrictTransition O (u F O A) v :=
    actualRankOneFrame_pullback_transition O A v β hO
  let E : (Scheme.Modules.pullback v).obj Q₀ ≅ P :=
    actualZariskiLinePower_pullbackIso O A v hO d ≪≫
    eqToIso (congrArg (fun w => actualZariskiGluedLine V (fun i k => w i k ^ d)) hFrame.symm)
  let _ := structureHasExt Z
  let cohomology := (SheafOfModules.toSheaf Z.ringCatSheaf) ⋙
    Sheaf.functorH (Opens.grothendieckTopology Z) 1
  let E' := cohomology.mapIso ((Scheme.Modules.pullback j).mapIso E)
  have hH1 : Subsingleton ((cohomology.obj
      ((Scheme.Modules.pullback j).obj ((Scheme.Modules.pullback v).obj Q₀)))) := by
    exact ⟨fun x y => (ConcreteCategory.bijective_of_isIso E'.hom).injective (hM.elim _ _)⟩
  exact hH1

end WP.AlgebraicGeometry.MarkedCurves
