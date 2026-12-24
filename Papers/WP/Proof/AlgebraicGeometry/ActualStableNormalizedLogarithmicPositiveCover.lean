import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedPositiveGenusLogarithmicZero
import Papers.WP.Proof.AlgebraicGeometry.ActualFramedDegreeOneSectionConversion
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedPositiveAffineCoverFromSectionWithZero

/-! Every original stable normalized logarithmic line has a genuine
affine positive power cover in any of its actual covering frames. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.ModuleHomSheaf
open WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {X : Scheme.{0}}
  [IsReduced X] [IsNoetherian X] [PreconnectedSpace X] (q : X ⟶ Spec (CommRingCat.of K))
  [IsProper q] {m n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X)
  (s : Fin m → (Spec (CommRingCat.of K) ⟶ X)) (j : Fin (n + 1))

private abbrev C := actualReducedCurveComponent (e j)
private abbrev N := actualIntegralSchemeNormalization (C e j)
private abbrev d (hMark : ∀ k, s k ≫ q = 𝟙 _) :=
  actualNormalizedComponentSpecialDivisorι q e s j hMark
private abbrev frameTransition {Y : Scheme.{0}} {ι : Type} {M : Y.Modules}
    (O : ι → Y.Opens) (F : ∀ i, M.over (O i) ≅ SheafOfModules.unit (Y.ringCatSheaf.over (O i)))
    (i j : ι) : Γ(Y, O i ⊓ O j) :=
  actualOpenFrameTransition O F i j

set_option maxRecDepth 3000 in
set_option maxHeartbeats 2100000 in
-- Attach the original nonzero section with a genuine zero to the exact framed normalization cover.
/-- The genuine branch-and-mark canonical twist of every original
stable normalized component has an affine nonvanishing cover by
actual positive powers in any chosen covering unit frame. -/
theorem actualStableNormalizedLogarithmic_affinePositiveCover
    [Finite (MarkedFamilyIso q q s s)]
    (hMark : ∀ k, s k ≫ q = 𝟙 _) (hNodal : AtWorstNodal q)
    (hDim : topologicalKrullDim X ≤ 1)
    {g : ℕ} (hRange : 2 < 2 * g + m)
    (hGenus : Module.finrank K (nativeStructureCohomology q 1) = g) :
    let _ := actualNormalizedComponent_isSeparated q e j hNodal
    let A := actualNormalizedComponentCanonicalModuleFrame q e j hNodal
    let L := homSheaf (N e j) (ideal (d q e s j hMark)) (actualCanonicalModuleAtlasLine A)
    ∀ {ι : Type} (O : ι → (N e j).Opens) (F : ∀ i, L.over (O i) ≅
      SheafOfModules.unit ((N e j).ringCatSheaf.over (O i))), iSup O = ⊤ →
      ∀ x : N e j, ∃ (b : ℕ) (_ : 0 < b)
          (t : actualZariskiLinePowerSections O (frameTransition O F) b),
        x ∈ actualZariskiLinePowerSections_nonvanishing O (frameTransition O F) t ∧
          IsAffineOpen (actualZariskiLinePowerSections_nonvanishing O (frameTransition O F) t) := by
  let _ := actualNormalizedComponent_isSeparated q e j hNodal
  let A := actualNormalizedComponentCanonicalModuleFrame q e j hNodal
  let L := homSheaf (N e j) (ideal (d q e s j hMark)) (actualCanonicalModuleAtlasLine A)
  change ∀ {ι : Type} (O : ι → (N e j).Opens) (F : ∀ i, L.over (O i) ≅
    SheafOfModules.unit ((N e j).ringCatSheaf.over (O i))), iSup O = ⊤ →
    ∀ x : N e j, ∃ (b : ℕ) (_ : 0 < b)
        (t : actualZariskiLinePowerSections O (frameTransition O F) b),
      x ∈ actualZariskiLinePowerSections_nonvanishing O (frameTransition O F) t ∧
        IsAffineOpen (actualZariskiLinePowerSections_nonvanishing O (frameTransition O F) t)
  intro ι O F hO x
  obtain ⟨w⟩ := exists_actualStableNormalizedLogarithmicSection_withRationalZero
    q e s j hMark hNodal hDim hRange hGenus
  let p := w.point
  let t := w.value
  have ht : t ≠ 0 := w.value_ne_zero
  have hz : (Scheme.Modules.pullback p).map t = 0 := w.value_pullback_zero
  let z := actualFramedDegreeOneSection L O F hO t
  have hz' : z ≠ 0 := actualFramedDegreeOneSection_nonzero L O F hO t ht
  let A₀ : Set (N e j) := actualZariskiLinePowerSections_nonvanishing O (frameTransition O F) z
  have hZ : A₀ᶜ.Nonempty :=
    ⟨p (IsLocalRing.closedPoint K),
      actualFramedDegreeOneSection_not_mem_nonvanishing_of_pullback_zero L O F hO p t hz _⟩
  have hIrr : Set.range (actualReducedCurveComponentι (e j)) ∈ irreducibleComponents X := by
    rw [actualReducedCurveComponentι, Scheme.IdealSheafData.range_subschemeι]
    exact (e j).property
  exact actualNodalNormalizedComponent_affinePositiveCover_of_sectionWithZero
    q hNodal (actualReducedCurveComponentι (e j)) hIrr O (frameTransition O F)
      hO (fun i j ↦ (actualOpenFrameTransition O F i j).isUnit)
      (actualOpenFrameTransition_diagonal O F)
      (fun i j k ↦ actualOpenFrameTransition_cocycle O F i j k inf_le_left
        (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right))
      (show 0 < 1 by decide) z hz' hZ x

end WP.AlgebraicGeometry.MarkedCurves
