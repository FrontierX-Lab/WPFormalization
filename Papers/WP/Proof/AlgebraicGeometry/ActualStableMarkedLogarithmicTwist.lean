import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedCartierSum
import Papers.WP.Proof.Geometry.LocallyFreeModuleHomPullbackIso

/-! The canonical logarithmic twist by all original ordered markings. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.SectionConormal WP.Geometry.OriginalMarkedCartier
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.LineFrame

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}} {g n : ℕ} (F : StableMarkedCurveFamily S g n)

private abbrev X := F.prestable.curve
private abbrev I := actualStableMarkingDivisorIdeal F
private abbrev σ := (I F).subschemeι

/-- The actual module of functions vanishing on the sum of all markings. -/
def actualStableMarkingIdealModule : (X F).Modules := ideal (σ F)

/-- The logarithmic marked twist of a genuine sheaf of modules on the
original curve, formed as the dual against the true effective marking ideal. -/
def actualStableMarkedLogarithmicTwist (M : (X F).Modules) : (X F).Modules :=
  homSheaf (X F) (actualStableMarkingIdealModule F) M

private theorem markedIdealChartFrame (x : X F) :
    ∃ (U : (X F).affineOpens), x ∈ U.val ∧
      Nonempty ((actualStableMarkingIdealModule F).restrict U.val.ι ≅ unit U.val.toScheme) := by
  obtain ⟨U, _, hx, hr, hreg⟩ := actualStableMarkingDivisorIdeal_effectiveCartier_over_any_base F x
  let j := U.val.ι
  let W : U.val.toScheme.affineOpens := ⟨⊤, isAffineOpen_top _⟩
  let V : (X F).affineOpens := ⟨j ''ᵁ W, W.property.image_of_isOpenImmersion j⟩
  have hV : V = U := Subtype.ext ((j.image_top_eq_opensRange).trans U.val.opensRange_ι)
  have hP : ∃ z : Γ(X F, V.val), (σ F).ker.ideal V = Ideal.span {z} ∧
      z ∈ nonZeroDivisorsRight Γ(X F, V.val) := by
    rw [hV, Scheme.IdealSheafData.ker_subschemeι]
    exact ⟨_, hr, hreg⟩
  obtain ⟨z, hz, hReg⟩ := hP
  let e := (j.appIso (⊤ : U.val.toScheme.Opens)).symm.commRingCatIsoToRingEquiv
  let q := e.symm z
  have hq : ((σ F).ker.comap j).ideal W = Ideal.span {q} := by
    rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
    change ((σ F).ker.ideal V).comap e.toRingHom = _
    rw [hz]
    exact span_comap_equiv e z
  have hRight : IsRightRegular q := isRightRegular_iff_mem_nonZeroDivisorsRight.mpr (by
    intro d hd
    apply e.injective
    rw [map_zero]
    apply hReg (e d)
    rw [← e.apply_symm_apply z, ← map_mul, hd, map_zero])
  have hRegular : IsRegular q := ⟨hRight.left_of_commute (fun _ => Commute.all _ _), hRight⟩
  exact ⟨U, hx, ⟨(principalChartKernelIso (σ F) j q hq hRegular).symm⟩⟩

private def actualMarkingIdealOverFrame {U : (X F).Opens}
    (e : (actualStableMarkingIdealModule F).restrict U.ι ≅ unit U.toScheme) :
    (actualStableMarkingIdealModule F).over U ≅ (unit (X F)).over U :=
  (Scheme.Modules.overEquiv U).fullyFaithfulFunctor.preimageIso
    ((Scheme.Modules.overFunctorEquiv U).app (actualStableMarkingIdealModule F) ≪≫ e ≪≫
      (Scheme.Modules.restrictUnitIso U.ι).symm ≪≫
      ((Scheme.Modules.overFunctorEquiv U).app (unit (X F))).symm)

set_option maxHeartbeats 1600000 in
-- Compare the actual ideal over its chosen affine principal chart.
/-- Actual affine neighborhoods trivialize the true Cartier marking ideal, so
on those neighborhoods the marked Hom twist restricts to the given sheaf. -/
theorem actualStableMarkedLogarithmicTwist_locally_over_any_base
    (M : (X F).Modules) (x : X F) :
    ∃ (U : (X F).affineOpens), x ∈ U.val ∧
      Nonempty ((actualStableMarkedLogarithmicTwist F M).restrict U.val.ι ≅
        M.restrict U.val.ι) := by
  obtain ⟨U, hx, ⟨e⟩⟩ := markedIdealChartFrame F x
  exact ⟨U, hx, ⟨schemeHomFrameIso (X F) (actualStableMarkingIdealModule F) M
    (actualMarkingIdealOverFrame F e)⟩⟩

/-- The original chart-wise twist interface over a locally Noetherian base. -/
theorem actualStableMarkedLogarithmicTwist_locally [IsLocallyNoetherian S]
    (M : (X F).Modules) (x : X F) :
    ∃ (U : (X F).affineOpens), x ∈ U.val ∧
      Nonempty ((actualStableMarkedLogarithmicTwist F M).restrict U.val.ι ≅ M.restrict U.val.ι) :=
  actualStableMarkedLogarithmicTwist_locally_over_any_base F M x

/-- The Hom comparison for the true marked twist is invertible after
arbitrary pullback, using the inferred rank-one Cartier frames. -/
theorem actualStableMarkedLogarithmicTwist_homComparison_isIso_over_any_base
    {Y : Scheme.{0}} (f : Y ⟶ X F) (M : (X F).Modules) :
    IsIso (WP.Geometry.ModuleHomSheaf.Pullback.comparison f
      (actualStableMarkingIdealModule F) M) := by
  classical
  choose U hU e using fun x : X F => markedIdealChartFrame F x
  let W : X F → (X F).Opens := fun x => (U x).val
  have hcover : iSup W = ⊤ := by
    apply top_unique
    intro x _
    exact Opens.mem_iSup.mpr ⟨x, hU x⟩
  exact comparison_isIso_of_unit_frames (X F) (actualStableMarkingIdealModule F) M f W hcover
    (fun x => actualMarkingIdealOverFrame F (e x).some)

/-- The original pullback comparison interface over a locally Noetherian base. -/
theorem actualStableMarkedLogarithmicTwist_homComparison_isIso [IsLocallyNoetherian S]
    {Y : Scheme.{0}} (f : Y ⟶ X F) (M : (X F).Modules) :
    IsIso (WP.Geometry.ModuleHomSheaf.Pullback.comparison f (actualStableMarkingIdealModule F) M) :=
  actualStableMarkedLogarithmicTwist_homComparison_isIso_over_any_base F f M

end WP.AlgebraicGeometry.MarkedCurves
