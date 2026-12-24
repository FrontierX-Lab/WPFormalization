import Papers.WP.Proof.AlgebraicGeometry.ActualNodalFramedLineEventualOrderedCech
import Papers.WP.Proof.AlgebraicGeometry.ActualStableGeometricPositiveCoverFromZeroSections
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedLineSectionIsoTransport
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedPositiveGenusLogarithmicZero
import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedClosedCoverDescent

/-! The actual normalized conductor comparison bounds the genuine
geometric logarithmic Čech complex in all positive degrees. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.Prestable WP.AlgebraicGeometry.AffineH1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {g m : ℕ}
  (F : StableMarkedCurveFamily (Spec (CommRingCat.of K)) g m)

private abbrev X := F.prestable.curve
private abbrev q := F.prestable.projection

local instance stableGeometricCechProperProjection : IsProper (q F) := F.prestable.proper

omit [IsAlgClosed K] [CharZero K] in
private theorem totalSeparated : (X F).IsSeparated := by
  refine ⟨?_⟩
  rw [← terminal.comp_from (q F)]
  infer_instance

omit [IsAlgClosed K] [CharZero K] in
private theorem totalNoetherian : IsNoetherian (X F) := by
  let _ := LocallyOfFiniteType.isLocallyNoetherian (q F)
  let _ := QuasiCompact.compactSpace_of_compactSpace (q F)
  exact ⟨⟩

omit [IsAlgClosed K] [CharZero K] in
private theorem totalReduced : IsReduced (X F) := by
  let _ : Flat (q F) := F.prestable.flat
  let _ : GeometricallyReduced (q F) := F.prestable.reduced
  exact GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian (q F)

private def actualCanonicalFrames (x : X F) : ActualRelativeCanonicalModuleFrame (q F) x := by
  let _ : Flat (q F) := F.prestable.flat
  let _ : LocallyOfFinitePresentation (q F) := F.prestable.lfp
  exact actualRelativeCanonicalModuleFrameChoice_arbitraryBase (q F)
    (fun K _ f => (F.prestable.geometricFibres K f).nodal) x

omit [IsAlgClosed K] [CharZero K] in
private theorem originalPrestable : PrestableFieldFibre (q F) g := by
  let p := pullback.fst (q F) (𝟙 (Spec (CommRingCat.of K)))
  have hp : p ≫ q F = pullback.snd (q F) (𝟙 _) := by
    rw [pullback.condition, Category.comp_id]
  have he : inv p ≫ pullback.snd (q F) (𝟙 _) = q F := by
    rw [← hp, IsIso.inv_hom_id_assoc]
  exact prestableFieldFibre_of_iso (F.prestable.geometricFibres K (𝟙 _)) (asIso p).symm he

variable {n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent (X F))

private abbrev ν (j : Fin (n + 1)) [IsReduced (X F)] [IsNoetherian (X F)] :=
  actualNormalizationComponentι (q F) e j ≫ (actualGenericStalkCoproductMap (X F)).fromNormalization
private abbrev hN := actualStableGeometricFamily_atWorstNodal F
private abbrev target (j : Fin (n + 1)) [IsReduced (X F)] [IsNoetherian (X F)] :=
  let _ := actualNormalizedComponent_isSeparated (q F) e j (hN F)
  let A := actualNormalizedComponentCanonicalModuleFrame (q F) e j (hN F)
  actualNormalizedComponentConductorTwist (q F) e j (actualCanonicalModuleAtlasLine A)

/-- The actual normalized pullbacks of the original canonical line
are compared with the exact original normalized conductor twists. -/
def ActualStableNormalizedCanonicalConductorComparison : Prop :=
  let _ := totalReduced F
  let _ := totalNoetherian F
  ∀ j : Fin (n + 1),
    Nonempty ((Scheme.Modules.pullback (ν F e j)).obj
      (actualStableCanonicalModuleLine_arbitraryBase F) ≅ target F e j)

variable (A : ActualStableLogarithmicFiniteFramesArbitraryBase F)

private abbrev O (i : Fin A.size) := (A.opens i).val
private abbrev u (i j : Fin A.size) : Γ(X F, O F A i ⊓ O F A j) :=
  actualOpenFrameTransition (O F A) A.frame i j
private abbrev Power (d : ℕ) := actualZariskiGluedLine (O F A) (fun i j => u F A i j ^ d)

set_option maxHeartbeats 3700000 in
-- Transport actual finite canonical coefficients and use the original normalized zero sections.
/-- The geometric original stable family's actual positive power
Čech complex is eventually exact in every positive degree once the
genuine normalized conductor comparison and zeros are supplied. -/
theorem exists_actualStableGeometricLogarithmicOrderedCech_positiveExact_of_conductorComparison
    (hCompare : ActualStableNormalizedCanonicalConductorComparison F e)
    (hZero : let _ := totalReduced F
         let _ := totalNoetherian F
         ActualNormalizedFramedModuleHasZeroSections (q F) e
           (actualStableCanonicalLogarithmicLine_arbitraryBase F)) :
    ∃ m : ℕ, ∀ d : ℕ, m ≤ d →
      actualOrderedCechPositiveExact (actualFiniteOrderedCechComplex
        ((affineGroundModuleSheafFunctor (q F)).obj (Power F A d)) (O F A)) := by
  let _ := totalReduced F
  let _ := totalNoetherian F
  let _ := totalSeparated F
  let C := actualCanonicalFrames F
  have hD : topologicalKrullDim (X F) ≤ 1 := (actualStableGeometricFamily_dimension F).le
  have hFinite (j : Fin (n + 1)) : Module.Finite K
      (((affineGroundModuleSheafFunctor (ν F e j ≫ q F)).obj
        ((Scheme.Modules.pullback (ν F e j)).obj (actualCanonicalModuleAtlasLine C))).obj.obj
          (op ⊤)) := by
    let r := ν F e j ≫ q F
    let _ : Module.Finite K (((affineGroundModuleSheafFunctor r).obj
        (target F e j)).obj.obj (op ⊤)) := by
      change Module.Finite K (((affineGroundModuleSheafFunctor (ν F e j ≫ q F)).obj
        (target F e j)).obj.obj (op ⊤))
      unfold ν
      rw [actualNormalizationComponentι_comp_normalization, Category.assoc]
      exact actualNormalizedConductorTwist_globalSections_finite (q F) e j (hN F) hD
    obtain ⟨E⟩ := hCompare j
    have E' : (Scheme.Modules.pullback (ν F e j)).obj (actualCanonicalModuleAtlasLine C) ≅
        target F e j := E
    exact actualGroundGlobalSections_finite_of_moduleIso r E'
  obtain ⟨m, hm⟩ := exists_actualNodalFramedLinePower_orderedCech_positiveExact
    (q F) (originalPrestable F) e C (actualStableCanonicalLogarithmicLine_arbitraryBase F)
    (O F A) A.frame A.covers (fun i => (A.opens i).property) hZero hFinite
  exact ⟨m, fun d hd => hm d hd (O F A) A.covers (fun i => (A.opens i).property)⟩

end WP.AlgebraicGeometry.MarkedCurves
