import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRetainedPositive
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalFramedLinePowerUniformNativeH1

/-! The power-to-line Hom on a normalized component vanishes at every exponent from two. -/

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

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} [IsReduced X] [IsNoetherian X] [ConnectedSpace X]
    (q : X ⟶ pt K) [IsProper q] {g m n : ℕ}
    (e : Fin (n + 1) ≃ IrreducibleComponent X)
    (L : X.Modules) {ι : Type} (O : ι → X.Opens)
    (A : ∀ i, L.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))

private abbrev N (i : Fin (n + 1)) :=
  actualIntegralSchemeNormalization (actualReducedCurveComponent (e i))
private abbrev ν (i : Fin (n + 1)) :=
  actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e i)) ≫
    actualReducedCurveComponentι (e i)
private abbrev u (i j : ι) : Γ(X, O i ⊓ O j) := actualOpenFrameTransition O A i j
private abbrev W (d : ℕ) := actualZariskiGluedLine O (fun i j => u L O A i j ^ d)

def PositiveAt (j : Fin (n + 1)) : Prop :=
  Nonempty (ActualLineRationalZero
    (actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j)) ≫
    actualReducedCurveComponentι (e j) ≫ q)
    ((Scheme.Modules.pullback (ν e j)).obj L))

set_option maxHeartbeats 1500000 in
-- Compare the power pulled to the normalization in its inherited frames.
omit [AlgebraicGeometry.IsReduced X] [AlgebraicGeometry.IsNoetherian X]
    [ConnectedSpace X] in
theorem positive_component (hO : iSup O = ⊤) (j : Fin (n + 1))
    (h : PositiveAt q e L j) (d : ℕ) (hd : 2 ≤ d) :
    Subsingleton ((Scheme.Modules.pullback (ν e j)).obj (W L O A d) ⟶
      (Scheme.Modules.pullback (ν e j)).obj L) := by
  let N' := N e j
  let f := ν e j
  let _ : IsFinite (actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j))) :=
    actualIntegralSchemeNormalizationMap_finite (actualReducedCurveComponentι (e j) ≫ q)
  let _ : IsFinite f := by unfold f ν; infer_instance
  let r := f ≫ q
  let _ : IsProper r := inferInstance
  let _ : IsLocallyNoetherian N' := LocallyOfFiniteType.isLocallyNoetherian r
  let _ : CompactSpace N' := QuasiCompact.compactSpace_of_compactSpace r
  let _ : IsNoetherian N' := ⟨⟩
  let M := (Scheme.Modules.pullback f).obj L
  let V (i : ι) := f ⁻¹ᵁ O i
  let B := actualRankOneFrame_pullback O A f (Iso.refl M) hO
  have hV : iSup V = ⊤ := f.iSup_preimage_eq_top hO
  obtain ⟨w⟩ := h
  have hM := actualIntegralFramedLinePower_hom_subsingleton_of_mono_into_line
    r M V B hV w.value w.value_ne_zero w.point w.value_pullback_zero (𝟙 M) d hd
  let E := actualZariskiLinePower_pullbackIso O A f hO d
  have he : (fun i j => (actualOpenFrameTransition V B i j : Γ(N', V i ⊓ V j))) =
      actualZariskiGluedLine_restrictTransition O (u L O A) f :=
    actualRankOneFrame_pullback_transition O A f (Iso.refl M) hO
  let E' := E ≪≫ eqToIso (congrArg (fun v => actualZariskiGluedLine V
    (fun i j => v i j ^ d)) he.symm)
  exact ⟨fun a b => (cancel_epi E'.inv).mp (hM.elim (E'.inv ≫ a) (E'.inv ≫ b))⟩

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
