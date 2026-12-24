import Papers.WP.Proof.AlgebraicGeometry.ActualPointedPrestableGeometricFibreStructure
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalOriginalComponentExternalNode
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkBadCanonicalFibre
import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalGlobalStructureDuality
import Papers.WP.Proof.AlgebraicGeometry.ActualFramedSectionRankOfTrivialNormalization
import Papers.WP.Proof.AlgebraicGeometry.ActualProperConnectedGroundConstants
import Papers.WP.Proof.AlgebraicGeometry.ActualIntegralFramedLinePowerHomVanishing
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalNormalizedConductorComponentCount
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalNormalizedRationalAttachment

/-! A rational normalized component of the original genus-at-least-two
geometric fibre with two unmarked branches meets another through a real node. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.CurveGenus WP.Geometry.Prestable
open WP.Geometry.SectionConormal

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R K : Type} [CommRing R] [Field K] [IsAlgClosed K] [CharZero K] {g : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g 1)
    (y : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))

private abbrev C := (cartesianStableFamily F y).prestable.curve
private abbrev q := (cartesianStableFamily F y).prestable.projection
private abbrev T := F.prestable.geometricFibres K y

variable {n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent (C F y)) (j : Fin (n + 1))

private abbrev N (i : Fin (n + 1)) :=
  actualIntegralSchemeNormalization (actualReducedCurveComponent (e i))
private abbrev ν (i : Fin (n + 1)) :=
  actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e i)) ≫
    actualReducedCurveComponentι (e i)

set_option maxRecDepth 4100 in
set_option maxHeartbeats 6600000 in
-- On one component, canonical sections inject into constants by normalization and duality.
/-- A genus-at-least-two original geometric fibre has an external node on
its rational normalized component with exactly two unmarked branches. -/
theorem actualForgetOnlyMarkBadFibre_exists_externalNode
    (hRange : 2 < 2 * g)
    (hGenus : Module.finrank K (nativeStructureCohomology (ν F y e j ≫ q F y) 1) = 0)
    (hBranches :
      letI : IsReduced (C F y) := actualPointedPrestableGeometricFibre_isReduced F.prestable y
      letI : IsNoetherian (C F y) := actualPointedPrestableGeometricFibre_isNoetherian F.prestable y
      letI : IsProper (q F y) := (T F y).proper
      Nat.card (originalNormalizedSpecialPoints (q F y) e
        (Fin.elim0 : Fin 0 → (Spec (CommRingCat.of K) ⟶ C F y)) j) = 2) :
    ∃ (k : Fin (n + 1)) (_ : j ≠ k) (x : C F y),
      x ∈ (e j).val ∧ x ∈ (e k).val ∧ x ∈ Set.range (actualNodalSingularι (q F y)) := by
  let _ : IsReduced (C F y) := actualPointedPrestableGeometricFibre_isReduced F.prestable y
  let _ : IsNoetherian (C F y) := actualPointedPrestableGeometricFibre_isNoetherian F.prestable y
  let _ : IsProper (q F y) := (T F y).proper
  let _ : ConnectedSpace (C F y) := actualPointedPrestableGeometricFibre_connectedSpace
    F.prestable y
  have hn : 0 < n := by
    by_contra h
    have h0 : n = 0 := Nat.eq_zero_of_not_pos h
    subst n
    let _ : Subsingleton (Fin (0 + 1)) := ⟨fun x y => Fin.ext (by
      have hx := x.isLt
      have hy := y.isLt
      omega)⟩
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    let G := cartesianStableFamily F y
    let _ : Flat (q F y) := G.prestable.flat
    let _ : LocallyOfFinitePresentation (q F y) := G.prestable.lfp
    let _ : (C F y).IsSeparated := ⟨by rw [← terminal.comp_from (q F y)]; infer_instance⟩
    let B (x : C F y) := actualRelativeCanonicalModuleFrameChoice_arbitraryBase (q F y)
      (fun E _ z => (G.prestable.geometricFibres E z).nodal) x
    let M := actualCanonicalModuleAtlasLine B
    let U (x : C F y) := (B x).originalOpen
    have hU : iSup U = ⊤ := by
      apply eq_top_iff.mpr
      intro x _
      exact Opens.mem_iSup.mpr ⟨x, (B x).originalOpen_mem⟩
    let frame (x : C F y) :=
      (actualOpenFrame_pullbackIso (actualOpenFrame_ofScheme (actualCanonicalModuleAtlasLine_frame
        B x))).symm
    let i := actualReducedCurveComponentι (e 0)
    let v := actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e 0))
    let f := ν F y e 0
    let _ : IsFinite v := actualIntegralSchemeNormalizationMap_finite (i ≫ q F y)
    let _ : Surjective v := actualIntegralSchemeNormalizationMap_surjective (i ≫ q F y)
    let _ : IsFinite f := inferInstanceAs (IsFinite (v ≫ i))
    have hi : Set.range i = (e 0).val := by
      change Set.range (actualReducedCurveComponentι (e 0)) = _
      rw [actualReducedCurveComponentι, Scheme.IdealSheafData.range_subschemeι]
      rfl
    let _ : Surjective i := ⟨by
      intro x
      let D : IrreducibleComponent (C F y) :=
        ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩
      have hD : D = e 0 := e.symm.injective (Subsingleton.elim _ _)
      have hx : x ∈ D.val := mem_irreducibleComponent
      exact (hi.symm ▸ (hD ▸ hx) : x ∈ Set.range i)⟩
    let _ : Surjective f := inferInstanceAs (Surjective (v ≫ i))
    let r := f ≫ q F y
    let _ : IsProper r := inferInstance
    let b := pullback.fst F.prestable.projection y
    let L := actualStableCanonicalModuleLine_arbitraryBase F
    let E : (Scheme.Modules.pullback b).obj L ≅ M :=
      actualStableCanonicalModuleLine_baseChangeIso_arbitraryBase F y
    let fNorm := actualNormalizationComponentι (q F y) e 0 ≫
      (actualGenericStalkCoproductMap (C F y)).fromNormalization
    have hfNorm : fNorm = f := actualNormalizationComponentι_comp_normalization (q F y) e 0
    let eBad : (Scheme.Modules.pullback (fNorm ≫ b)).obj L ≅ unit (N F y e 0) :=
      actualForgetOnlyMarkBadCanonicalFibre_unitIso F y e 0 hGenus hBranches
    let eUnit : (Scheme.Modules.pullback f).obj M ≅ unit (N F y e 0) :=
      ((Scheme.Modules.pullback f).mapIso E).symm ≪≫
        (Scheme.Modules.pullbackComp f b).app L ≪≫
        (Scheme.Modules.pullbackCongr (congrArg (· ≫ b) hfNorm.symm)).app L ≪≫ eBad
    have hConst := actualProperConnectedReduced_groundConstants_bijective r
    have hLe := actualFramedGlobalSections_finrank_le_one_of_trivialFinitePullback
      (q F y) r f rfl M U hU frame eUnit hConst
    have hG : Module.finrank K (((affineGroundModuleSheafFunctor (q F y)).obj M).obj.obj
        (op ⊤)) = g :=
      actualPrestableCanonicalGlobalSections_finrank (q F y) (T F y) B
    rw [hG] at hLe
    omega
  obtain ⟨k, hne, x, hx, hother, hnode⟩ :=
    actualNodalOriginalComponent_meetsOther_atOriginalNode (q F y) e j hn
  exact ⟨k, hne, x, hx, hother, hnode⟩

set_option maxRecDepth 4100 in
set_option maxHeartbeats 3200000 in
-- The external conductor node has rational lifts on both original components.
/-- The attachment of the same original component is realized by rational
sections on two distinct original normalized components. -/
theorem actualForgetOnlyMarkBadFibre_exists_rationalAttachment
    (hRange : 2 < 2 * g)
    (hGenus : Module.finrank K (nativeStructureCohomology (ν F y e j ≫ q F y) 1) = 0)
    (hBranches :
      letI : IsReduced (C F y) := actualPointedPrestableGeometricFibre_isReduced F.prestable y
      letI : IsNoetherian (C F y) := actualPointedPrestableGeometricFibre_isNoetherian F.prestable y
      letI : IsProper (q F y) := (T F y).proper
      Nat.card (originalNormalizedSpecialPoints (q F y) e
        (Fin.elim0 : Fin 0 → (Spec (CommRingCat.of K) ⟶ C F y)) j) = 2) :
    ∃ (k : Fin (n + 1)) (_ : k ≠ j) (x : Spec (CommRingCat.of K) ⟶ N F y e j)
      (z : Spec (CommRingCat.of K) ⟶ N F y e k),
      x ≫ ν F y e j ≫ q F y = 𝟙 _ ∧ x ≫ ν F y e j = z ≫ ν F y e k := by
  let _ : IsReduced (C F y) := actualPointedPrestableGeometricFibre_isReduced F.prestable y
  let _ : IsNoetherian (C F y) := actualPointedPrestableGeometricFibre_isNoetherian F.prestable y
  let _ : IsProper (q F y) := (T F y).proper
  obtain ⟨k, hne, t, htj, htk, ht⟩ :=
    actualForgetOnlyMarkBadFibre_exists_externalNode F y e j hRange hGenus hBranches
  exact actualNodalNormalizedComponents_rationalAttachment_of_externalBranch (q F y) e j
    (T F y).nodal (T F y).dimension.le
    (actualNodalNormalizedConductor_externalBranch_of_component_intersection
      (q F y) e hne htj htk ht)

end WP.AlgebraicGeometry.MarkedCurves
