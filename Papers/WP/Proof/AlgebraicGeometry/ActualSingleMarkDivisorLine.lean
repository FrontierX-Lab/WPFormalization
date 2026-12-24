import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedCartierSheaf
import Papers.WP.Proof.Geometry.LocallyFreeModuleHomPullbackIso

/-! The positive Cartier line of one actual marking is obtained from the
dual of its own ideal. Its canonical section is the original ideal
inclusion, viewed in that dual. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.LineFrame

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}} {g n : ℕ} (F : StableMarkedCurveFamily S g n) (k : Fin n)

private abbrev X := F.prestable.curve
private abbrev I := ideal (F.prestable.marks k)

/-- The positive line of the actual kth Cartier section. -/
def actualSingleMarkDivisorLine : (X F).Modules :=
  homSheaf (X F) (I F k) (unit (X F))

/-- The canonical section uses the original ideal inclusion. -/
def actualSingleMarkDivisorSection : unit (X F) ⟶ actualSingleMarkDivisorLine F k :=
  (homUnitIso (X F) (unit (X F))).inv ≫
    mapHom (X F) (unit (X F)) (unit (X F)) (inclusion (F.prestable.marks k)) (𝟙 _)

private def overFrame {U : (X F).Opens} (e : (I F k).restrict U.ι ≅ unit U.toScheme) :
    (I F k).over U ≅ (unit (X F)).over U :=
  (Scheme.Modules.overEquiv U).fullyFaithfulFunctor.preimageIso
    ((Scheme.Modules.overFunctorEquiv U).app (I F k) ≪≫ e ≪≫
      (Scheme.Modules.restrictUnitIso U.ι).symm ≪≫
      ((Scheme.Modules.overFunctorEquiv U).app (unit (X F))).symm)

/-- The dual is trivialized on the same genuine section-ideal charts. -/
theorem actualSingleMarkDivisorLine_locallyTrivial_over_any_base (x : X F) :
    ∃ (U : (X F).affineOpens), x ∈ U.val ∧
      Nonempty ((actualSingleMarkDivisorLine F k).restrict U.val.ι ≅ unit U.val.toScheme) := by
  obtain ⟨U, hx, ⟨e⟩⟩ := actualStableMarkedCartierSheaf_locallyTrivial_over_any_base F k x
  exact ⟨U, hx, ⟨schemeHomFrameIso (X F) (I F k) (unit (X F)) (overFrame F k e) ≪≫
    Scheme.Modules.restrictUnitIso U.val.ι⟩⟩

/-- One genuine free generator on each original affine open proves
local freeness of the actual single-mark divisor line. -/
theorem actualSingleMarkDivisorLine_locallyFree_over_any_base :
    (actualSingleMarkDivisorLine F k).IsLocallyFree := by
  classical
  let M := actualSingleMarkDivisorLine F k
  choose U hU e using fun x : X F => actualSingleMarkDivisorLine_locallyTrivial_over_any_base F k x
  let W : X F → (X F).Opens := fun x => (U x).val
  have hcover : iSup W = ⊤ := by
    apply top_unique
    intro x _
    exact Opens.mem_iSup.mpr ⟨x, hU x⟩
  let frame (x : X F) : M.over (W x) ≅ (unit (X F)).over (W x) :=
    (Scheme.Modules.overEquiv (W x)).fullyFaithfulFunctor.preimageIso
      ((Scheme.Modules.overFunctorEquiv (W x)).app M ≪≫ (e x).some ≪≫
        (Scheme.Modules.restrictUnitIso (W x).ι).symm ≪≫
        ((Scheme.Modules.overFunctorEquiv (W x)).app (unit (X F))).symm)
  let free (x : X F) : SheafOfModules.free (R := (X F).ringCatSheaf.over (W x)) PUnit ≅
      M.over (W x) :=
    coproductUniqueIso (fun _ : PUnit => SheafOfModules.unit ((X F).ringCatSheaf.over (W x))) ≪≫
      (frame x).symm
  let q : SheafOfModules.LocalGeneratorsData M :=
    { I := X F
      X := W
      coversTop := (Opens.coversTop_iff (X F) W).mpr hcover
      generators x := (SheafOfModules.free.generatingSections PUnit).ofEpi (free x).hom }
  have hq : q.IsLocallyFreeData := by
    constructor
    intro x
    change IsIso (((SheafOfModules.free.generatingSections PUnit).ofEpi (free x).hom).π)
    rw [SheafOfModules.GeneratingSections.ofEpi_π, SheafOfModules.free.generatingSections_π]
    erw [Category.id_comp]
    exact (free x).isIso_hom
  exact q.isLocallyFree

/-- The genuine positive Cartier line commutes with module-Hom pullback
as soon as its original defining ideal has the Cartier frames above. -/
theorem actualSingleMarkDivisorLine_homComparison_isIso_over_any_base
    {Y : Scheme.{0}} (f : Y ⟶ X F) :
    IsIso (WP.Geometry.ModuleHomSheaf.Pullback.comparison f (I F k) (unit (X F))) := by
  classical
  choose U hU e using
    fun x : X F => actualStableMarkedCartierSheaf_locallyTrivial_over_any_base F k x
  let W : X F → (X F).Opens := fun x => (U x).val
  have hcover : iSup W = ⊤ := by
    apply top_unique
    intro x _
    exact Opens.mem_iSup.mpr ⟨x, hU x⟩
  exact comparison_isIso_of_unit_frames (X F) (I F k) (unit (X F)) f W hcover
    (fun x => overFrame F k (e x).some)


/-- The original locally Noetherian form. -/
theorem actualSingleMarkDivisorLine_locallyTrivial [IsLocallyNoetherian S] (x : X F) :
    ∃ (U : (X F).affineOpens), x ∈ U.val ∧
      Nonempty ((actualSingleMarkDivisorLine F k).restrict U.val.ι ≅ unit U.val.toScheme) :=
  actualSingleMarkDivisorLine_locallyTrivial_over_any_base F k x

/-- The original locally Noetherian form. -/
theorem actualSingleMarkDivisorLine_locallyFree [IsLocallyNoetherian S] :
    (actualSingleMarkDivisorLine F k).IsLocallyFree :=
  actualSingleMarkDivisorLine_locallyFree_over_any_base F k

/-- The original locally Noetherian form. -/
theorem actualSingleMarkDivisorLine_homComparison_isIso [IsLocallyNoetherian S]
    {Y : Scheme.{0}} (f : Y ⟶ X F) :
    IsIso (WP.Geometry.ModuleHomSheaf.Pullback.comparison f (I F k) (unit (X F))) :=
  actualSingleMarkDivisorLine_homComparison_isIso_over_any_base F k f

end WP.AlgebraicGeometry.MarkedCurves
