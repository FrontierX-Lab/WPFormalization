import Papers.WP.Proof.AlgebraicGeometry.ActualPrestableMarkedSum
import Papers.WP.Proof.Geometry.LocallyFreeModuleHomPullbackIso

/-! The canonical logarithmic twist by all original ordered markings. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.SectionConormal WP.Geometry.OriginalMarkedCartier
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.LineFrame

namespace WP.AlgebraicGeometry.MarkedCurves.PrestableLog

open WP.Geometry.Prestable

variable {S : Scheme.{0}} {g n : ℕ} (F : PointedPrestableFamily S g n)

private abbrev X := F.curve
private abbrev I := markingDivisorIdeal F
private abbrev σ := (I F).subschemeι

/-- The actual module of functions vanishing on the sum of all markings. -/
def markingIdealModule : (X F).Modules := ideal (σ F)

/-- The logarithmic marked twist of a genuine sheaf of modules on the
original curve, formed as the dual against the true effective marking ideal. -/
def markedLogarithmicTwist (M : (X F).Modules) : (X F).Modules :=
  homSheaf (X F) (markingIdealModule F) M

private theorem markedIdealChartFrame (x : X F) :
    ∃ (U : (X F).affineOpens), x ∈ U.val ∧
      Nonempty ((markingIdealModule F).restrict U.val.ι ≅ unit U.val.toScheme) := by
  obtain ⟨U, _, hx, hr, hreg⟩ := markingDivisorIdeal_effectiveCartier F x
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
    (e : (markingIdealModule F).restrict U.ι ≅ unit U.toScheme) :
    (markingIdealModule F).over U ≅ (unit (X F)).over U :=
  (Scheme.Modules.overEquiv U).fullyFaithfulFunctor.preimageIso
    ((Scheme.Modules.overFunctorEquiv U).app (markingIdealModule F) ≪≫ e ≪≫
      (Scheme.Modules.restrictUnitIso U.ι).symm ≪≫
      ((Scheme.Modules.overFunctorEquiv U).app (unit (X F))).symm)

set_option maxHeartbeats 1600000 in
-- Compare the actual ideal over its chosen affine principal chart.
/-- Actual affine neighborhoods trivialize the true Cartier marking ideal, so
on those neighborhoods the marked Hom twist restricts to the given sheaf. -/
theorem markedLogarithmicTwist_locally
    (M : (X F).Modules) (x : X F) :
    ∃ (U : (X F).affineOpens), x ∈ U.val ∧
      Nonempty ((markedLogarithmicTwist F M).restrict U.val.ι ≅
        M.restrict U.val.ι) := by
  obtain ⟨U, hx, ⟨e⟩⟩ := markedIdealChartFrame F x
  exact ⟨U, hx, ⟨schemeHomFrameIso (X F) (markingIdealModule F) M
    (actualMarkingIdealOverFrame F e)⟩⟩
/-- The Hom comparison for the true marked twist is invertible after
arbitrary pullback, using the inferred rank-one Cartier frames. -/
theorem markedLogarithmicTwist_homComparison_isIso
    {Y : Scheme.{0}} (f : Y ⟶ X F) (M : (X F).Modules) :
    IsIso (WP.Geometry.ModuleHomSheaf.Pullback.comparison f
      (markingIdealModule F) M) := by
  classical
  choose U hU e using fun x : X F => markedIdealChartFrame F x
  let W : X F → (X F).Opens := fun x => (U x).val
  have hcover : iSup W = ⊤ := by
    apply top_unique
    intro x _
    exact Opens.mem_iSup.mpr ⟨x, hU x⟩
  exact comparison_isIso_of_unit_frames (X F) (markingIdealModule F) M f W hcover
    (fun x => actualMarkingIdealOverFrame F (e x).some)
private def restrictModulesToSubopen {X : Scheme.{0}} (M : X.Modules)
    {U V : X.Opens} (h : V ≤ U) :
    M.restrict V.ι ≅ (Scheme.Modules.restrictFunctor (X.homOfLE h)).obj (M.restrict U.ι) :=
  (Scheme.Modules.restrictFunctorCongr (Scheme.homOfLE_ι X h).symm).app M ≪≫
    (Scheme.Modules.restrictFunctorComp (X.homOfLE h) U.ι).app M
/-- Intersect the actual Cartier and line frames on the original curve.
The logarithmic twist retains one free generator on those opens. -/
theorem markedLogarithmicTwist_rankOneFrames
    (M : (X F).Modules)
    (h : ∀ x : X F, ∃ U : (X F).Opens, x ∈ U ∧ Nonempty (M.restrict U.ι ≅ unit U.toScheme))
    (x : X F) :
    ∃ V : (X F).Opens, x ∈ V ∧
      Nonempty ((markedLogarithmicTwist F M).restrict V.ι ≅ unit V.toScheme) := by
  obtain ⟨U, hxU, ⟨eU⟩⟩ := markedLogarithmicTwist_locally F M x
  obtain ⟨W, hxW, ⟨eW⟩⟩ := h x
  let V := U.val ⊓ W
  let N := markedLogarithmicTwist F M
  have hVU : V ≤ U.val := inf_le_left
  have hVW : V ≤ W := inf_le_right
  let j := (X F).homOfLE hVU
  let k := (X F).homOfLE hVW
  exact ⟨V, ⟨hxU, hxW⟩, ⟨restrictModulesToSubopen N hVU ≪≫
    (Scheme.Modules.restrictFunctor j).mapIso eU ≪≫
    (restrictModulesToSubopen M hVU).symm ≪≫
    restrictModulesToSubopen M hVW ≪≫ (Scheme.Modules.restrictFunctor k).mapIso eW ≪≫
    Scheme.Modules.restrictUnitIso k⟩⟩

end WP.AlgebraicGeometry.MarkedCurves.PrestableLog
