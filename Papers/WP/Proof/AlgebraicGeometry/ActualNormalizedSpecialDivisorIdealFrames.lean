import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedComponentSpecialDivisor
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedComponentConductorLine
import Papers.WP.Proof.Geometry.OriginalExtAmbientTwist

/-! The genuine branch-and-mark divisor has an actual invertible ideal
on each original normalized component. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.SectionConormal

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {X : Scheme.{0}}
  [IsReduced X] [IsNoetherian X] (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q]
  {m n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X)
  (s : Fin m → (Spec (CommRingCat.of K) ⟶ X)) (j : Fin (n + 1))

private abbrev N := actualIntegralSchemeNormalization (actualReducedCurveComponent (e j))
private abbrev d (hMark : ∀ k, s k ≫ q = 𝟙 _) :=
  actualNormalizedComponentSpecialDivisorι q e s j hMark

set_option maxHeartbeats 1600000 in
-- Use the actual regular affine source generator and retain its genuine ideal sheaf.
/-- The original normalized branch-and-mark ideal can be framed on
an actual affine neighborhood of each point. -/
theorem actualNormalizedComponentSpecialDivisorIdeal_rankOneFrames
    (hMark : ∀ k, s k ≫ q = 𝟙 _) (hNodal : AtWorstNodal q)
    (hDim : topologicalKrullDim X ≤ 1) (x : N e j) :
    ∃ (U : (N e j).affineOpens), x ∈ U.val ∧ Nonempty
      ((ideal (d q e s j hMark)).over U.val ≅
        SheafOfModules.unit ((N e j).ringCatSheaf.over U.val)) := by
  let I := ideal (d q e s j hMark)
  obtain ⟨U, a, hx, ha, hReg⟩ :=
    actualNormalizedComponentSpecialDivisor_effectiveCartier q e s j hMark hNodal hDim x
  obtain ⟨E⟩ := closedImmersionIdeal_frame_from_regularGenerator (d q e s j hMark) U a ha hReg
  let F := Scheme.Modules.overFunctorEquiv U.val
  refine ⟨U, hx, ⟨?_⟩⟩
  change I.over U.val ≅ (unit (N e j)).over U.val
  exact (Scheme.Modules.overEquiv U.val).fullyFaithfulFunctor.preimageIso
    (F.app I ≪≫ E ≪≫ (Scheme.Modules.restrictUnitIso U.val.ι).symm ≪≫ (F.app (unit (N e j))).symm)

set_option maxHeartbeats 1500000 in
-- The actual affine frames supply the local generators of the literal ideal module.
/-- The original normalized branch-and-mark ideal is locally free. -/
theorem actualNormalizedComponentSpecialDivisorIdeal_locallyFree
    (hMark : ∀ k, s k ≫ q = 𝟙 _) (hNodal : AtWorstNodal q)
    (hDim : topologicalKrullDim X ≤ 1) : (ideal (d q e s j hMark)).IsLocallyFree := by
  classical
  let I := ideal (d q e s j hMark)
  choose U hU F using actualNormalizedComponentSpecialDivisorIdeal_rankOneFrames q e s j
    hMark hNodal hDim
  let W := fun x : N e j ↦ (U x).val
  have hCover : iSup W = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    exact Opens.mem_iSup.mpr ⟨x, hU x⟩
  let a (x : N e j) : SheafOfModules.free (R := (N e j).ringCatSheaf.over (W x)) PUnit ≅
      I.over (W x) :=
    coproductUniqueIso (fun _ : PUnit ↦ SheafOfModules.unit ((N e j).ringCatSheaf.over (W x))) ≪≫
      (F x).some.symm
  let M : SheafOfModules.LocalGeneratorsData I :=
    { I := N e j
      X := W
      coversTop := (Opens.coversTop_iff (N e j) W).mpr hCover
      generators x := (SheafOfModules.free.generatingSections PUnit).ofEpi (a x).hom }
  have hM : M.IsLocallyFreeData := by
    constructor
    intro x
    change IsIso (((SheafOfModules.free.generatingSections PUnit).ofEpi (a x).hom).π)
    rw [SheafOfModules.GeneratingSections.ofEpi_π, SheafOfModules.free.generatingSections_π]
    erw [Category.id_comp]
    exact (a x).isIso_hom
  exact M.isLocallyFree

end WP.AlgebraicGeometry.MarkedCurves
