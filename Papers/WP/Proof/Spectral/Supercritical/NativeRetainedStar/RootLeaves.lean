import Papers.WP.Proof.Spectral.Supercritical.NativeRetainedStar.Native
import Papers.WP.Proof.Spectral.Supercritical.RootLeafIsolation.Source

/-! Genuine actual retained-edge eligibility supplies the physical score,
and the proved nested-event exclusion supplies isolated root leaves.
No root-leaf or per-piece trimmed-mass conclusion is a wanted input. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
universe u v w z
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators Classical
namespace WP.V5.Stage1.NativeRetainedStar
open Set MeasureTheory WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.RandomGeometry
open WP.External.ShortActualCutRealizationGeometry WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL
open WP.V5.PreassignedCut WP.V5.Stage1.CoherentLift WP.V5.Stage1.RetainedCapBudget
open WP.V5.Stage1.FermiCollar WP.V5.DenseGeometry WP.Critical
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}{H:HyperbolicCurveGeometry.{u,v,w} G}
    (A:AmbientRealization H)(T:MulticurveTopology.{u,v,w,z} G H)
    (AC:AmbientCurveCompatibility A T)(Cuts:ActualCutRealizationData A T AC.complete_domain)
    (C:CollarGeometry G H T)
    {g n k:ℕ}(o:T.Orbit g n k)(X:G.Moduli g n (fun _=>0))
    (kappa:Fin k→H.Primitive g n X)(ho:T.orbitMem o X kappa)
    (l:SL2Lift (sourceDeck (A.model g n X).surface))
local notation "B"=>A.model g n X
local notation "hc"=>AC.complete_domain g n X
local instance rootStarDiscrete : DiscreteTopology l.group:=source_lift_discrete (B).surface l
local instance rootStarFree : IsCancelSMul l.group ℍ:=source_lift_free (B).surface l
local notation "F"=>cutClasses (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l (physicalCut A X kappa)
local notation "Rpiece"=>CutComponentRealization.piece (Cuts.cut o X kappa ho)

include C in
theorem actual_native_retained_edge_root_leaf (hg:17≤ g)
    (p:Fin (T.cut o).components→ℍ)(hp:∀c,p c∈cutOpen l.group F)
    (hY:∀c,sourceImage B hc l F (p c)=(Rpiece c).point '' intrinsicInterior (Rpiece c).model)
    (root:Fin (T.cut o).components)(hroot:0<(T.cut o).genus root)
    (U:Fin k→Finset (Fin (T.cut o).components))
    (hside:∀e,(T.cut o).IsSide e (U e))(hgen:∀e,(T.cut o).SideGenus (U e) 0)
    (b R delta:ℝ)(hdelta:delta≤ b/4)(hcollar:delta<2*Real.arsinh 1)
    (hQ:0< primitivePlanarEffectiveScale g n)(hlen:∀e,H.length (kappa e)≤ delta)
    (hX:X∉WP.V5.Stage1.NestedPlanarOrbits.nestedPathEvent T (physicalP*R) delta):
    let E:=retainedSourceEdges A T AC o X kappa l p U (actualTrimmedAmbient l.group F b)
      b (R/Real.sqrt (primitivePlanarEffectiveScale g n))
    (∀e∈E,U e={PlanarCut.childEnd (T.cut o) U e} ∧
      PlanarCut.parentEnd (T.cut o) U e=root ∧(T.cut o).internalEdges (U e)=∅) ∧
    Function.Injective (fun e:{e:Fin k//e∈E}=>PlanarCut.childEnd (T.cut o) U e.val) ∧
    selectedNativeCapMass A T AC o X kappa l p U (actualTrimmedAmbient l.group F b)
        b (R/Real.sqrt (primitivePlanarEffectiveScale g n))=
      ∑e∈E,(ConvexDomain.canonicalArea (pieceGroup l.group F (p (PlanarCut.childEnd (T.cut o) U e)))
        (pieceDomain l.group F (p (PlanarCut.childEnd (T.cut o) U e)))
        ((closedPieceAmbientMap l.group F (p (PlanarCut.childEnd (T.cut o) U e))) ⁻¹'
          actualTrimmedAmbient l.group F b)).toReal:=by
  dsimp only
  let E:=retainedSourceEdges A T AC o X kappa l p U (actualTrimmedAmbient l.group F b)
    b (R/Real.sqrt (primitivePlanarEffectiveScale g n))
  have hiso:∀e∈E,U e={PlanarCut.childEnd (T.cut o) U e} ∧
      PlanarCut.parentEnd (T.cut o) U e=root ∧(T.cut o).internalEdges (U e)=∅:=by
    intro e he
    have hlabel:H.planarSide (kappa e)=some ((T.cut o).cuspSet (U e)):=
      (T.planarSide_iff o X kappa ho (by omega) e _).mpr ⟨U e,hside e,hgen e,rfl⟩
    have hb:=retained_source_edge_eligible A T AC Cuts o X kappa ho l p hp hY U
      (actualTrimmedAmbient l.group F b) b (R/Real.sqrt (primitivePlanarEffectiveScale g n)) delta
      hdelta e he (hlen e) (hside e) (hgen e) _ hlabel rfl
    rw [WP.RandomGeometry.planarPrimitiveCuspType_of_side H (kappa e) _ hlabel] at hb
    have hden:0<(((T.cut o).cuspSet (U e)).card:ℝ)-1:=by
      have hh:(2:ℝ)≤((T.cut o).cuspSet (U e)).card:=by exact_mod_cast H.planar_stable (kappa e) _ hlabel
      linarith
    have hs:0< Real.sqrt (primitivePlanarEffectiveScale g n):=Real.sqrt_pos.mpr hQ
    have hscore:Real.sqrt (primitivePlanarEffectiveScale g n)*H.length (kappa e)/
        ((((T.cut o).cuspSet (U e)).card:ℝ)-1)≤ physicalP*R:=by
      apply (div_le_iff₀ hden).mpr
      have hm:=mul_le_mul_of_nonneg_left hb.2 hs.le
      convert hm using 1
      field_simp
    exact RootLeafIsolation.actual_short_cut_low_score_isolated T C hg X o kappa ho root hroot U hside hgen
      (physicalP*R) delta hcollar hQ hlen hX e hscore
  refine ⟨hiso,?_,?_⟩
  · intro e f hef
    apply Subtype.ext
    by_contra hne
    have hneSide:=RootLeafIsolation.distinct_sides_ne (T.cut o) e.val f.val (U e.val) (U f.val)
      (hside e.val) (hside f.val) hne
    apply hneSide
    rw [(hiso e.val e.property).1,(hiso f.val f.property).1]
    exact congrArg (fun v:Fin (T.cut o).components=>({v}:Finset (Fin (T.cut o).components))) hef
  · unfold selectedNativeCapMass
    apply Finset.sum_congr rfl
    intro e he
    simp only [nativeSideMass,(hiso e he).1,Finset.sum_singleton]

end WP.V5.Stage1.NativeRetainedStar
