import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteRelativeLineGlobalSections
import Papers.WP.Proof.AlgebraicGeometry.ActualStableFamilyFiniteLineAfterLocalCover
import Papers.WP.Proof.AlgebraicGeometry.ActualGroundGlobalSectionsFlatBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneFramePowers
import Mathlib.RingTheory.Finiteness.Descent

/-! Global sections of a line on the original prestable scheme descend from
the finite projection of its actual faithfully flat local base change. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.ProjectiveH1 WP.Geometry.Prestable
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem framed_quasicoherent {Y : Scheme.{0}} {L : Y.Modules}
    {ι : Type} (O : ι → Y.Opens)
    (G : ∀ i, L.over (O i) ≅ SheafOfModules.unit (Y.ringCatSheaf.over (O i)))
    (hO : iSup O = ⊤) : L.IsQuasicoherent := by
  let u (i j : ι) : Γ(Y, O i ⊓ O j) := (actualOpenFrameTransition O G i j).val
  let : (actualZariskiGluedLine O u).IsLocallyFree := actualZariskiGluedLine_locallyFree O u
    (actualOpenFrameTransition_diagonal O G)
    (fun i j k => actualOpenFrameTransition_cocycle O G i j k inf_le_left
      (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right)) hO
  exact (SheafOfModules.isQuasicoherent _).prop_of_iso (actualRankOneCoordinatesIso O G hO).symm
    (inferInstance : (actualZariskiGluedLine O u).IsQuasicoherent)

variable {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Algebra ℚ R]
  {g n : ℕ} (F : PointedPrestableFamily (Spec (CommRingCat.of R)) g n)

set_option maxHeartbeats 2200000 in
-- Retain the original pullback square and the actual inverse-image module frames.
/-- Over a Noetherian local rational algebra, the original prestable family has
a finite module of global sections for every line given by an open frame cover. -/
theorem actualPrestableFramedModule_globalSections_finite (M : F.curve.Modules)
    {ι : Type} (O : ι → F.curve.Opens)
    (G : ∀ i, M.over (O i) ≅ SheafOfModules.unit (F.curve.ringCatSheaf.over (O i)))
    (hO : iSup O = ⊤) :
    Module.Finite R (((affineGroundModuleSheafFunctor F.projection).obj M).obj.obj (op ⊤)) := by
  obtain ⟨A, _, t, hNoetherian, hff, f, hf, ht⟩ :=
    exists_actualPrestableFiniteLine_after_localCover (R := R) F
  let : IsNoetherianRing A := hNoetherian
  let : Algebra R A := (Spec.preimage t).hom.toAlgebra
  let : Module.FaithfullyFlat R A := hff
  let : IsProper F.projection := F.proper
  let : IsFinite f := hf
  let : M.IsQuasicoherent := framed_quasicoherent O G hO
  let i := pullback.fst F.projection t
  let p := pullback.snd F.projection t
  have H : IsPullback i p F.projection (Spec.algebraMap R A) := by
    rw [show Spec.algebraMap R A = t from Spec.map_preimage t]
    exact IsPullback.of_hasPullback _ _
  let N := (Scheme.Modules.pullback i).obj M
  let V (j : ι) := i ⁻¹ᵁ O j
  let J := actualRankOneFrame_pullback O G i (Iso.refl N) hO
  have hV : iSup V = ⊤ := i.iSup_preimage_eq_top hO
  let : N.IsQuasicoherent := framed_quasicoherent V J hV
  have top : Module.Finite A (((affineGroundModuleSheafFunctor p).obj N).obj.obj (op ⊤)) := by
    have h := actualFiniteRelativeProjectiveLine_framedModule_globalSections_finite f N V J hV
    rw [ht] at h
    exact h
  let e := actualGroundPullbackTopSectionsTensorEquiv_of_flat H M N (𝟙 N)
  have : Module.Finite A
      (A ⊗[R] ((affineGroundModuleSheafFunctor F.projection).obj M).obj.obj (op ⊤)) :=
    Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  exact Module.Finite.of_finite_tensorProduct_of_faithfullyFlat A

/-- This includes all powers of the original line with its given transition functions. -/
theorem actualPrestableFramedPower_globalSections_finite {M : F.curve.Modules}
    {ι : Type} (O : ι → F.curve.Opens)
    (G : ∀ i, M.over (O i) ≅ SheafOfModules.unit (F.curve.ringCatSheaf.over (O i)))
    (hO : iSup O = ⊤) (d : ℕ) :
    Module.Finite R (((affineGroundModuleSheafFunctor F.projection).obj
      (actualZariskiGluedLine O (fun i j => actualOpenFrameTransition O G i j ^ d))).obj.obj
        (op ⊤)) := by
  refine actualPrestableFramedModule_globalSections_finite F _ O
    (actualZariskiGluedLine_overFrame O (fun i j => actualOpenFrameTransition O G i j ^ d)
      ?_ ?_) hO
  · intro i
    rw [map_pow, actualOpenFrameTransition_diagonal O G i, one_pow]
  · intro i j k
    dsimp only
    rw [map_pow, map_pow, map_pow, ← mul_pow, actualOpenFrameTransition_cocycle O G i j k
      inf_le_left (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right)]

end WP.AlgebraicGeometry.MarkedCurves
