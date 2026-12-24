import Papers.WP.Proof.Spectral.Supercritical.OriginalBranchArea.Native

/-! Literal native area below a labelled original cut edge, restricted to a
common ambient mask. In the application this mask is the actual physical
trimming complement, never an assumed mass/area comparison field. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
universe u v w z
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators Classical
namespace WP.V5.Stage1.RetainedCapBudget
open Set MeasureTheory WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL
open WP.V5.PreassignedCut WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}{H:HyperbolicCurveGeometry.{u,v,w} G}
    (A:AmbientRealization H)(T:MulticurveTopology.{u,v,w,z} G H)
    (AC:AmbientCurveCompatibility A T)(Cuts:ActualCutRealizationData A T AC.complete_domain)
    {g n k:ℕ}(o:T.Orbit g n k)(X:G.Moduli g n (fun _=>0))
    (kappa:Fin k→H.Primitive g n X)(ho:T.orbitMem o X kappa)
    (l:SL2Lift (sourceDeck (A.model g n X).surface))
local notation "B"=>A.model g n X
local notation "hc"=>AC.complete_domain g n X
local instance massDiscrete : DiscreteTopology l.group:=source_lift_discrete (B).surface l
local instance massFree : IsCancelSMul l.group ℍ:=source_lift_free (B).surface l
local notation "F"=>cutClasses (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l (physicalCut A X kappa)
local notation "R"=>CutComponentRealization.piece (Cuts.cut o X kappa ho)

def nativeSideMass (p:Fin (T.cut o).components→ℍ)
    (U:Finset (Fin (T.cut o).components))(K:Set (OrbitSurface l.group)):ℝ:=
  (∑c∈U,ConvexDomain.canonicalArea (pieceGroup l.group F (p c)) (pieceDomain l.group F (p c))
    ((closedPieceAmbientMap l.group F (p c)) ⁻¹' K)).toReal

lemma nativeSideMass_nonneg (p:Fin (T.cut o).components→ℍ)
    (U:Finset (Fin (T.cut o).components))(K:Set (OrbitSurface l.group)):
    0≤nativeSideMass A T AC o X kappa l p U K:=ENNReal.toReal_nonneg

/-- The original cut's actual branch mask mass has the source 2pi(k-1)
bound for EVERY given same-image chamber family and EVERY actual mask. -/
theorem nativeSideMass_le
    (p:Fin (T.cut o).components→ℍ)(hp:∀c,p c∈cutOpen l.group F)
    (hY:∀c,sourceImage B hc l F (p c)=(R c).point '' intrinsicInterior (R c).model)
    (e:Fin k)(U:Finset (Fin (T.cut o).components))
    (hside:(T.cut o).IsSide e U)(hgen:(T.cut o).SideGenus U 0)(K:Set (OrbitSurface l.group)):
    nativeSideMass A T AC o X kappa l p U K≤2*Real.pi*((((T.cut o).cuspSet U).card:ℝ)-1):=by
  have hu:=LogCuspBudget.planar_side_vertex_budget (T.cut o) (T.cut_stable o) e U hside hgen
  have hupos:0<U.card:=Finset.card_pos.mpr hside.1
  have htwo:(2:ℝ)≤(((T.cut o).cuspSet U).card:ℝ):=by exact_mod_cast (show 2≤((T.cut o).cuspSet U).card by omega)
  have hn:0≤2*Real.pi*((((T.cut o).cuspSet U).card:ℝ)-1):=mul_nonneg (by positivity) (by linarith)
  have ha:=(SourceBranchArea.original_native_planar_branch_area A T AC Cuts o X kappa ho l p hp hY e U hside hgen).2 K
  have ht:=ENNReal.toReal_mono ENNReal.ofReal_ne_top ha
  rw [ENNReal.toReal_ofReal hn] at ht
  exact ht

end WP.V5.Stage1.RetainedCapBudget
