import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRetainedPowerOnComponent
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalOriginalComponentExternalNode
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalNormalizedRationalAttachment
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalNormalizedConductorComponentCount
import Papers.WP.Proof.AlgebraicGeometry.ActualTrivialLineHomDetectionAtAttachment
import Papers.WP.Proof.AlgebraicGeometry.ActualTrivialPullbackLinePowerIso
import Papers.WP.Proof.AlgebraicGeometry.ActualProperCurveConstants

/-! The attaching point controls the sole trivial component. -/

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

def PositiveExceptOne : Prop :=
  (∀ j, PositiveAt q e L j) ∨
    (0 < n ∧ ∃ k, Nonempty ((Scheme.Modules.pullback (ν e k)).obj L ≅ unit (N e k)) ∧
      ∀ j, j ≠ k → PositiveAt q e L j)

set_option maxHeartbeats 2300000 in
-- Apply componentwise detection and use the shared rational point at the exceptional attachment.
theorem power_to_line (hN : AtWorstNodal q) (hD : topologicalKrullDim X ≤ 1)
    (hO : iSup O = ⊤) (h : PositiveExceptOne q e L)
    (d : ℕ) (hd : 2 ≤ d) : Subsingleton (W L O A d ⟶ L) := by
  let D := W L O A d
  let E := actualFramedLinePower_overFrame L O A d
  let a (i : ι) := (actualOpenFrame_pullbackIso (E i)).symm
  let b (i : ι) := (actualOpenFrame_pullbackIso (A i)).symm
  rcases h with h|⟨hn,k,⟨eL⟩,h⟩
  · refine ⟨fun u v => actualCurveNormalizedComponents_detect_framedMaps q e D L O hO
      a b (s := u) (t := v) ?_⟩
    exact fun j => (positive_component q e L O A hO j (h j) d hd).elim _ _
  obtain ⟨k',hk,z,hz,hz',hs⟩ := actualNodalOriginalComponent_meetsOther_atOriginalNode q e k hn
  have hr := actualNodalNormalizedComponents_rationalAttachment_of_externalBranch q e k hN hD
    (actualNodalNormalizedConductor_externalBranch_of_component_intersection q e hk hz hz' hs)
  obtain ⟨j,hj,x,y,hx,hy⟩ := hr
  let _ : IsFinite (actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e k))) :=
    actualIntegralSchemeNormalizationMap_finite (actualReducedCurveComponentι (e k) ≫ q)
  let _ : IsProper (ν e k ≫ q) := by unfold ν; infer_instance
  have hconst := (actualProperReducedConnected_constants (ν e k ≫ q) x hx).2
  let eD := actualTrivialPullbackFramedLinePower_unitIso O A (ν e k) hO eL d
  exact actualNormalizedLineHom_subsingleton_of_oneTrivialComponent q e k D L O hO a b
    (fun l hl => positive_component q e L O A hO l (h l hl) d hd)
    eD eL hconst ⟨j,hj,x,y,hx,hy⟩

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
