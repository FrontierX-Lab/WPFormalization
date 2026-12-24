import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRetainedPowerDual
import Papers.WP.Proof.AlgebraicGeometry.ActualDelignePrestableInclusion
import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicUniformNativeH1

/-! Uniform H¹ vanishing with at most one trivial normalized component. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained

open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.ModuleHomSheaf
open WP.Geometry.ModuleHomSheaf.UnitPullback WP.Geometry.ModuleHomSheaf.Pullback
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.ProjectiveLineSpecialPoints WP.AlgebraicGeometry.CurveGenus

local notation:max "pt " R:max => Spec (CommRingCat.of R)


open WP.Geometry.GroundSections WP.AlgebraicGeometry.AffineH1
open WP.AlgebraicGeometry.ProjectiveH1 WP.Geometry.ModuleHomSheaf.Gluing


open PrestableLog
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {g m n : ℕ} (F : PointedPrestableFamily (pt K) g m)
    [IsReduced F.curve] [IsNoetherian F.curve] [ConnectedSpace F.curve]
    (e : Fin (n + 1) ≃ IrreducibleComponent F.curve)
    {ι : Type} (O : ι → F.curve.Opens)
    (A : ∀ i, (canonicalLogarithmicLine F).over (O i) ≅
      SheafOfModules.unit (F.curve.ringCatSheaf.over (O i)))

private abbrev u (i j : ι) : Γ(F.curve, O i ⊓ O j) := actualOpenFrameTransition O A i j
private abbrev W (d : ℕ) := actualZariskiGluedLine O (fun i j => u F O A i j ^ d)

set_option maxHeartbeats 2400000 in
-- Compose with the logarithmic inclusion on the dense complement of the actual marked divisor.
theorem native_zero (hO : iSup O = ⊤) (P : PrestableFieldFibre F.projection g)
    (h : PositiveExceptOne F.projection e (canonicalLogarithmicLine F))
    (d : ℕ) (hd : 2 ≤ d) :
    Subsingleton (actualNativeAffineModuleCohomology F.projection (W F O A d) 1) := by
  let _ := F.proper
  let _ := F.flat
  let _ := F.lfp
  let _ : F.curve.IsSeparated := ⟨by rw [← terminal.comp_from F.projection]; infer_instance⟩
  let B (x : F.curve) := actualRelativeCanonicalModuleFrameChoice_arbitraryBase F.projection
    (fun K _ f => (F.geometricFibres K f).nodal) x
  let M := actualCanonicalModuleAtlasLine B
  let L := canonicalLogarithmicLine F
  let D := W F O A d
  let _ : D.IsLocallyFree := actualZariskiLinePower_locallyFree O A hO d
  let _ : D.IsQuasicoherent := inferInstance
  let E := actualFramedLinePower_overFrame L O A d
  let H (x : F.curve) := (B x).originalOpen
  let G (x : F.curve) := actualOpenFrame_ofScheme (actualCanonicalModuleAtlasLine_frame B x)
  let V (k : ι × F.curve) := O k.1 ⊓ H k.2
  have hV : iSup V = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (hO.symm ▸ Opens.mem_top x)
    exact Opens.mem_iSup.mpr ⟨(i,x),hi,(B x).originalOpen_mem⟩
  let a (k : ι × F.curve) := (actualOpenFrame_pullbackIso (actualOpenFrame_restrict
    (show V k ≤ O k.1 from inf_le_left) (E k.1))).symm
  let b (k : ι × F.curve) := (actualOpenFrame_pullbackIso (actualOpenFrame_restrict
    (show V k ≤ H k.2 from inf_le_right) (G k.2))).symm
  have hL : Subsingleton (D ⟶ L) :=
    power_to_line F.projection e L O A P.nodal P.dimension.le hO h d hd
  obtain ⟨U,hU,hI⟩ := includeLog_dense F M
  let _ : NoetherianSpace ↥U.toScheme :=
    U.ι.isOpenEmbedding.isEmbedding.isInducing.noetherianSpace
  let _ : QuasiCompact U.ι := ⟨fun _ _ _ => NoetherianSpace.isCompact _⟩
  let I : M ⟶ L := includeLog F M
  let R := Scheme.Modules.pullback U.ι
  have hM : Subsingleton (D ⟶ M) := by
    refine ⟨fun f g => ?_⟩
    apply actualDenseOpen_detects_framedModuleMaps U hU D M V hV a b
    apply (cancel_mono (R.map I)).mp
    rw [← R.map_comp, ← R.map_comp, hL.elim (f ≫ I) (g ≫ I)]
  apply actualPrestableCanonicalHomSubsingleton_nativeH1 F.projection P B D O E hO
  exact ⟨fun f g => (globalHomEquiv F.curve D M).injective (hM.elim _ _)⟩

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
