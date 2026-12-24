import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedComponentCartierConductor
import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedLogarithmicTwist

/-! The actual normalized conductor ideal gives a line and its genuine
logarithmic twist on each original normalized component. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable
open WP.Geometry.SectionConormal WP.Geometry.OriginalMarkedCartier
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.LineFrame

namespace WP.AlgebraicGeometry.MarkedCurves

set_option maxHeartbeats 1700000 in
-- Transport the specified regular generator to the top ring of the same affine open.
/-- A literal affine regular generator frames the actual ideal of a closed immersion. -/
theorem closedImmersionIdeal_frame_from_regularGenerator {D X : Scheme.{0}}
    (d : D ⟶ X) [IsClosedImmersion d] (U : X.affineOpens) (r : Γ(X, U.val))
    (hr : d.ker.ideal U = Ideal.span {r}) (hReg : r ∈ nonZeroDivisorsRight Γ(X, U.val)) :
    Nonempty ((ideal d).restrict U.val.ι ≅ unit U.val.toScheme) := by
  let j := U.val.ι
  let W : U.val.toScheme.affineOpens := ⟨⊤, isAffineOpen_top _⟩
  let V : X.affineOpens := ⟨j ''ᵁ W, W.property.image_of_isOpenImmersion j⟩
  have hV : V = U := Subtype.ext ((j.image_top_eq_opensRange).trans U.val.opensRange_ι)
  have hP : ∃ z : Γ(X, V.val), d.ker.ideal V = Ideal.span {z} ∧
      z ∈ nonZeroDivisorsRight Γ(X, V.val) := by
    rw [hV]
    exact ⟨r, hr, hReg⟩
  obtain ⟨z, hz, hReg⟩ := hP
  let e := (j.appIso (⊤ : U.val.toScheme.Opens)).symm.commRingCatIsoToRingEquiv
  let a := e.symm z
  have ha : (d.ker.comap j).ideal W = Ideal.span {a} := by
    rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
    change (d.ker.ideal V).comap e.toRingHom = _
    rw [hz]
    exact span_comap_equiv e z
  have hRight : IsRightRegular a := isRightRegular_iff_mem_nonZeroDivisorsRight.mpr (by
    intro t ht
    apply e.injective
    rw [map_zero]
    apply hReg (e t)
    rw [← e.apply_symm_apply z, ← map_mul, ht, map_zero])
  have hRegular : IsRegular a := ⟨hRight.left_of_commute (fun _ ↦ Commute.all _ _), hRight⟩
  exact ⟨(principalChartKernelIso d j a ha hRegular).symm⟩

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {X : Scheme.{0}}
  [IsReduced X] [IsNoetherian X]
  (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q] {n : ℕ}
  (e : Fin (n + 1) ≃ IrreducibleComponent X) (j : Fin (n + 1))

private abbrev N (j : Fin (n + 1)) :=
  actualIntegralSchemeNormalization (actualReducedCurveComponent (e j))

private abbrev d := actualNormalizedComponentConductorι q e j

/-- The original ideal module cutting out the true normalized branch scheme. -/
def actualNormalizedComponentConductorIdealModule : (N e j).Modules := ideal (d q e j)

/-- The actual logarithmic twist by the normalized branches, formed by
the Hom sheaf against their ideal on the same normalized component. -/
def actualNormalizedComponentConductorTwist (M : (N e j).Modules) : (N e j).Modules :=
  homSheaf (N e j) (actualNormalizedComponentConductorIdealModule q e j) M

/-- The actual conductor ideal has a rank-one frame around every point
of the original normalized component. -/
theorem actualNormalizedComponentConductorIdealModule_rankOneFrames
    (hNodal : AtWorstNodal q) (hDim : topologicalKrullDim X ≤ 1) (x : N e j) :
    ∃ (U : (N e j).affineOpens), x ∈ U.val ∧
      Nonempty ((actualNormalizedComponentConductorIdealModule q e j).restrict U.val.ι ≅
        unit U.val.toScheme) := by
  let _ : IsClosedImmersion (d q e j) := inferInstance
  obtain ⟨U, r, hx, hr, hReg⟩ :=
    actualNormalizedComponentConductor_effectiveCartier q e j hNodal hDim x
  exact ⟨U, hx, closedImmersionIdeal_frame_from_regularGenerator (d q e j) U r hr hReg⟩

private def conductorIdealOverFrame {U : (N e j).Opens}
    (a : (actualNormalizedComponentConductorIdealModule q e j).restrict U.ι ≅ unit U.toScheme) :
    (actualNormalizedComponentConductorIdealModule q e j).over U ≅ (unit (N e j)).over U :=
  let F := Scheme.Modules.overFunctorEquiv U
  (Scheme.Modules.overEquiv U).fullyFaithfulFunctor.preimageIso
    (F.app (actualNormalizedComponentConductorIdealModule q e j) ≪≫ a ≪≫
      (Scheme.Modules.restrictUnitIso U.ι).symm ≪≫ (F.app (unit (N e j))).symm)

/-- The true conductor twist on the original normalized component
restricts on each Cartier frame to the original module there. -/
theorem actualNormalizedComponentConductorTwist_locally
    (hNodal : AtWorstNodal q) (hDim : topologicalKrullDim X ≤ 1) (M : (N e j).Modules) (x : N e j) :
    ∃ (U : (N e j).affineOpens), x ∈ U.val ∧
      Nonempty ((actualNormalizedComponentConductorTwist q e j M).restrict U.val.ι ≅
        M.restrict U.val.ι) := by
  obtain ⟨U, hx, ⟨a⟩⟩ :=
    actualNormalizedComponentConductorIdealModule_rankOneFrames q e j hNodal hDim x
  exact ⟨U, hx, ⟨schemeHomFrameIso (N e j) (actualNormalizedComponentConductorIdealModule q e j) M
    (conductorIdealOverFrame q e j a)⟩⟩

/-- The actual conductor twist has the genuine module pullback
comparison, with no flatness condition on the new source. -/
theorem actualNormalizedComponentConductorTwist_homComparison_isIso
    (hNodal : AtWorstNodal q) (hDim : topologicalKrullDim X ≤ 1)
    {Y : Scheme.{0}} (f : Y ⟶ N e j) (M : (N e j).Modules) :
    IsIso (WP.Geometry.ModuleHomSheaf.Pullback.comparison f
      (actualNormalizedComponentConductorIdealModule q e j) M) := by
  classical
  choose U hx a using fun x : N e j ↦
    actualNormalizedComponentConductorIdealModule_rankOneFrames q e j hNodal hDim x
  let W : N e j → (N e j).Opens := fun x ↦ (U x).val
  have hCover : iSup W = ⊤ := by
    apply top_unique
    intro x _
    exact Opens.mem_iSup.mpr ⟨x, hx x⟩
  exact comparison_isIso_of_unit_frames (N e j)
    (actualNormalizedComponentConductorIdealModule q e j) M f W hCover
    (fun x ↦ conductorIdealOverFrame q e j (a x).some)

end WP.AlgebraicGeometry.MarkedCurves
