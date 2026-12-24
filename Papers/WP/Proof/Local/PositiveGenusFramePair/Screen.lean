import Papers.WP.Proof.Local.PositiveGenusFramePair.Loops
import Papers.WP.Proof.Local.ConformalWitness.SuppliedLiftShortPair.SingleCrossing

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.FramePair
open WP.V5.Stage1 WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral WP.V5.Stage1.CoherentLift
open WP.V5.Local.ConformalWitness.ShortNetwork WP.V5.Local.ConformalWitness.Neighborhoods
open WP.V5.Local.ConformalWitness.RootedGeodesics WP.V5.Local.ConformalWitness.BasedLoops
open WP.V5.Local.ConformalWitness.RoseCurves
open WP.V5.Local.ConformalWitness.IntersectionCandidate WP.V5.Local.ConformalWitness.ActualCrossing
open WP.V5.Local.ConformalWitness.SuppliedLiftShortPair
open WP.External.HyperbolicPacking WP.External.ShortLoopStraighteningGeometry
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge

variable (Gamma : SurfaceGroup) (l : SL2Lift (Deck Gamma))
local instance originalLiftDiscrete : DiscreteTopology l.group:=lift_discrete (Deck Gamma) l
local instance originalLiftFree : IsCancelSMul l.group ℍ:=by
  let :=native_free_of_torsionFree (Deck Gamma) Gamma.property.2
  exact lift_free (Deck Gamma) l

/-- An ORIGINAL alternating screen seen at actual frame x supplies two
original source-lift primitive axes crossing once, simple, with their original
periods <=n and true displacement bounds at x.I. No I-shortness is asserted
for the conjugated original-source generators, and no C3 is supplied. -/
theorem actual_reframed_screen_short_once_pair (x : PSL2) (n : ℕ)
    (hScreen : alternatingPair (reframedSurface Gamma x) n) :
    ∃u : Fin 2→PrimitiveAxis (DeckGroup l.group) univ,
      SingleCrossing (FreeLoops.primitiveLoop l.group (u 0)) (FreeLoops.primitiveLoop l.group (u 1)) ∧
      ∀i,(FreeLoops.primitiveLoop l.group (u i)).Simple ∧ (u i).period≤(n:ℝ) ∧
        dist (x • UpperHalfPlane.I)
          ((l.equivalence ((deckEquiv l.group).symm (u i).deck):PSL2) • (x • UpperHalfPlane.I))≤(n:ℝ) := by
  let :=nativeMetric Gamma
  let :=nativeMetric (reframedSurface Gamma x)
  obtain ⟨a,hGood,hAlt⟩:=hScreen
  have hS : ∀i,rootScreen n (a i):=by
    intro i
    fin_cases i
    · exact hGood.2.1
    · exact hGood.2.2.1
  have hSelf : ∀i,parameterFibers (reframedSurface Gamma x) selfAllowed (a i) (a i):=by
    intro i
    fin_cases i
    · exact hGood.2.2.2.1
    · exact hGood.2.2.2.2.1
  let m:=classicalLift (Deck (reframedSurface Gamma x)) (reframedSurface Gamma x).property.2
  obtain ⟨hd,hfree,u,hCross,hu⟩:=original_short_primitive_singleCrossing
    (reframedSurface Gamma x) m n a hGood.1 hS hSelf hGood.2.2.2.2.2 hAlt
  let :=hd
  let :=hfree
  let v : Fin 2→PrimitiveAxis (DeckGroup l.group) univ:=fun i=>frameAxis Gamma x l m (u i)
  have hMap (i : Fin 2) :=frameAxis_primitiveLoop_map Gamma x l m (u i)
  have hCrossNative : SingleCrossing
      (SourceLoops.mapLoop (nativeLiftIsometry Gamma l) (FreeLoops.primitiveLoop l.group (v 0)))
      (SourceLoops.mapLoop (nativeLiftIsometry Gamma l) (FreeLoops.primitiveLoop l.group (v 1))) := by
    have hc:=singleCrossing_mapLoop (nativeReframe Gamma x).symm _ _ hCross
    rw [←hMap 0,←hMap 1] at hc
    exact hc
  have hCrossSource : SingleCrossing (FreeLoops.primitiveLoop l.group (v 0))
      (FreeLoops.primitiveLoop l.group (v 1)) := by
    have hc:=singleCrossing_mapLoop (nativeLiftIsometry Gamma l).symm _ _ hCrossNative
    simpa only [SourceLoops.mapLoop_symm_mapLoop] using hc
  refine ⟨v,hCrossSource,?_⟩
  intro i
  have hsMap : (SourceLoops.mapLoop (nativeLiftIsometry Gamma l) (FreeLoops.primitiveLoop l.group (v i))).Simple := by
    rw [hMap i]
    exact (SourceLoops.mapLoop_simple_iff (nativeReframe Gamma x).symm _).mpr (hu i).2.2.1
  refine ⟨(SourceLoops.mapLoop_simple_iff (nativeLiftIsometry Gamma l) _).mp hsMap,(hu i).2.2.2.1,?_⟩
  have he : (l.equivalence ((deckEquiv l.group).symm (v i).deck):PSL2)=x*a i*x⁻¹:=by
    rw [frameAxis_endpoint]
    rw [(hu i).1]
  rw [he,mul_smul,mul_smul,inv_smul_smul]
  exact ((isometry_smul ℍ x).dist_eq _ _).le.trans (rootScreen_displacement_le n (a i) (hS i))

end WP.V5.Local.FramePair
