import Papers.WP.Proof.AlgebraicGeometry.ActualNodalFramedLinePowerUniformNativeH1
import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicDenseCanonicalInclusion
import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicClosedFibreVanishing

/-! The original stable logarithmic powers have zero first cohomology
uniformly from degree two on the actual characteristic-zero field curves. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.CurveGenus
open WP.AlgebraicGeometry.ProjectiveH1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [CharZero K] {g n : ℕ}
  (F : StableMarkedCurveFamily (Spec (CommRingCat.of K)) g n)
  (A : ActualStableLogarithmicFiniteFramesArbitraryBase F)

private abbrev q := F.prestable.projection
private abbrev X := F.prestable.curve
private abbrev O (i : Fin A.size) := (A.opens i).val
private abbrev u (i j : Fin A.size) : Γ(X F, O F A i ⊓ O F A j) :=
  actualOpenFrameTransition (O F A) A.frame i j
private abbrev Power (d : ℕ) := actualZariskiGluedLine (O F A) (fun i j => u F A i j ^ d)

omit [CharZero K] in
private theorem originalPrestable : PrestableFieldFibre (q F) g := by
  let p := pullback.fst (q F) (𝟙 (Spec (CommRingCat.of K)))
  have hp : p ≫ q F = pullback.snd (q F) (𝟙 _) := by
    rw [pullback.condition, Category.comp_id]
  have he : inv p ≫ pullback.snd (q F) (𝟙 _) = q F := by
    rw [← hp, IsIso.inv_hom_id_assoc]
  exact prestableFieldFibre_of_iso (F.prestable.geometricFibres K (𝟙 _)) (asIso p).symm he

omit [CharZero K] in
private theorem componentList [IsNoetherian (X F)] :
    ∃ m : ℕ, Nonempty (Fin (m + 1) ≃ IrreducibleComponent (X F)) := by
  let : GeometricallyConnected (q F) := F.prestable.connected
  let : Surjective (q F) := inferInstance
  obtain ⟨x, _⟩ := (q F).surjective (IsLocalRing.closedPoint K)
  let C := IrreducibleComponent (X F)
  let : Finite C := (NoetherianSpace.finite_irreducibleComponents (α := ↥(X F))).to_subtype
  let : Nonempty C :=
    ⟨⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩⟩
  let : Fintype C := Fintype.ofFinite C
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt (Fintype.card_pos (α := C)))
  exact ⟨m, ⟨(finCongr hm.symm).trans (Fintype.equivFin C).symm⟩⟩

set_option maxRecDepth 2800 in
set_option maxHeartbeats 3900000 in
-- The actual geometric family supplies both the normalized sections and the inclusion.
/-- Every original geometric stable logarithmic power of exponent at least two
has zero native H¹ and exact positive ordered Čech complex. -/
theorem actualStableGeometricLogarithmic_uniformVanishing [IsAlgClosed K]
    (hRange : 2 < 2 * g + n) (d : ℕ) (hd : 2 ≤ d) :
    Subsingleton (actualNativeAffineModuleCohomology (q F) (Power F A d) 1) ∧
      actualOrderedCechPositiveExact (actualFiniteOrderedCechComplex
        ((affineGroundModuleSheafFunctor (q F)).obj (Power F A d)) (O F A)) := by
  let _ : IsProper (q F) := F.prestable.proper
  let _ : Flat (q F) := F.prestable.flat
  let _ : LocallyOfFinitePresentation (q F) := F.prestable.lfp
  let _ : GeometricallyReduced (q F) := F.prestable.reduced
  let _ : IsLocallyNoetherian (X F) := LocallyOfFiniteType.isLocallyNoetherian (q F)
  let _ : CompactSpace (X F) := QuasiCompact.compactSpace_of_compactSpace (q F)
  let _ : IsNoetherian (X F) := ⟨⟩
  let _ : IsReduced (X F) := GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian (q F)
  let _ : (X F).IsSeparated := ⟨by rw [← terminal.comp_from (q F)]; infer_instance⟩
  obtain ⟨m, ⟨e⟩⟩ := componentList F
  let B (x : X F) := actualRelativeCanonicalModuleFrameChoice_arbitraryBase (q F)
    (fun K _ f => (F.prestable.geometricFibres K f).nodal) x
  let L := actualStableCanonicalLogarithmicLine_arbitraryBase F
  let M := actualStableCanonicalModuleLine_arbitraryBase F
  let P := originalPrestable F
  let I : actualCanonicalModuleAtlasLine B ⟶ L :=
    actualStableMarkedLogarithmicTwist_inclusion F M
  have hZero := actualStableGeometricLogarithmic_hasNormalizedZeroSections_of_comparisons
    F e hRange (actualStableNormalizedLogarithmicSpecialDivisorComparison_of_original F e)
  have hI (j : Fin (m + 1)) :=
    exists_actualStableNormalizedDenseOpen_logarithmicInclusion_isIso F e M j P.nodal P.dimension.le
  have hNative : Subsingleton (actualNativeAffineModuleCohomology (q F) (Power F A d) 1) :=
    actualNodalFramedLinePower_nativeH1_subsingleton_ge_two (q F) P e B L
      (O F A) A.frame A.covers hZero I hI d hd
  let _ : (Power F A d).IsLocallyFree :=
    actualZariskiLinePower_locallyFree (O F A) A.frame A.covers d
  exact ⟨hNative, actualNodal_orderedCech_positiveExact_of_nativeH1_zero (q F)
    P.nodal P.dimension.le e (Power F A d) (O F A) A.covers
    (fun i => (A.opens i).property) hNative⟩

set_option maxHeartbeats 2350000 in
-- Compare the inherited original logarithmic frames through the algebraic closure square.
/-- The same fixed lower bound gives exactness over the original field. -/
theorem actualStableLogarithmicUniformOrderedCech_positiveExact_of_field
    (hRange : 2 < 2 * g + n) (d : ℕ) (hd : 2 ≤ d) :
    actualOrderedCechPositiveExact (actualFiniteOrderedCechComplex
      ((affineGroundModuleSheafFunctor (q F)).obj (Power F A d)) (O F A)) := by
  let C := AlgebraicClosure K
  let b := Spec.map (CommRingCat.ofHom (algebraMap K C))
  let G := cartesianStableFamily F b
  let D := actualStableLogarithmicFramesOfBaseChange F A b
  let : IsProper (q F) := F.prestable.proper
  let : (X F).IsSeparated := ⟨by rw [← terminal.comp_from (q F)]; infer_instance⟩
  apply actualRankOnePowerSections_orderedCech_positiveExact_of_faithfullyFlat
    (IsPullback.of_hasPullback (q F) b) (O F A) A.frame d A.covers
    (fun i => (A.opens i).property)
  let f := pullback.fst (q F) b
  let V := fun i => f ⁻¹ᵁ O F A i
  change actualOrderedCechPositiveExact (actualFiniteOrderedCechComplex
    ((affineGroundModuleSheafFunctor G.prestable.projection).obj
      (actualZariskiGluedLine V (fun i j =>
        actualZariskiGluedLine_restrictTransition (O F A) (u F A) f i j ^ d))) V)
  rw [← actualStableLogarithmicFramesOfBaseChange_transition F A b]
  exact (actualStableGeometricLogarithmic_uniformVanishing G D hRange d hd).2

/-- Degree two is a uniform bound for original stable logarithmic native H¹
over every characteristic-zero field. -/
theorem actualStableLogarithmicUniformNativeH1_zero_of_field
    (hRange : 2 < 2 * g + n) (d : ℕ) (hd : 2 ≤ d) :
    Subsingleton (actualNativeAffineModuleCohomology (q F) (Power F A d) 1) := by
  let _ : (Power F A d).IsLocallyFree :=
    actualZariskiLinePower_locallyFree (O F A) A.frame A.covers d
  exact actualGroundAffineOrderedCechNativeH1_zero_of_positiveExact (q F) (Power F A d)
    (O F A) A.covers (fun i => (A.opens i).property)
    (actualStableLogarithmicUniformOrderedCech_positiveExact_of_field F A hRange d hd)

end WP.AlgebraicGeometry.MarkedCurves
