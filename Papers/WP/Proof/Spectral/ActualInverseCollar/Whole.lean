import Papers.WP.Proof.Spectral.ActualInverseCollar.Budget
import Papers.WP.Proof.Spectral.CompactPositiveMinmax.Classical

noncomputable section
set_option autoImplicit false
universe u v w z
namespace WP.V5.Spectral.InverseCollarChain
open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.Joint
open WP.Geometry.HyperbolicModel
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.ShortCollarSelection
open WP.V5.Spectral.InverseShort WP.V5.Spectral.NetLowCount WP.V5.Spectral.ActualLowMean
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.RegularizedHeat.HeatExpectation
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

/-- Complete original deterministic displayed comparison, with the exact
approved ordinary compact minmax supplied INTERNALLY. No variational,
count, curvature, injectivity, area-bound or norm result is a caller field. -/
theorem actual_full_inverse_collar_chain : FullInverseCollarChainTarget :=
 full_chain_of_normal_minmax
   WP.V5.Spectral.CompactPositiveMinmax.Classical.compact_weak_h1_positive_minmax

/-- Original same WP source, ALL genus/cusp pairs and ALL individual
surfaces, BEFORE averaging. The genuine source area identity is produced
internally. Both counts are finite before taking their real values. -/
theorem source_full_inverse_collar_chain
 {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}{H:HyperbolicCurveGeometry.{u,v,w} G}
 (Top:MulticurveTopology.{u,v,w,z} G H)(A:AmbientRealization H)(AC:AmbientCurveCompatibility A Top)
 (B:SourceBundle A AC.complete_domain)(W:ClassicalWPSource B)(hGraph:SourceGraphCertificates W):
 ∃K t0:ℝ,0<K ∧0<t0 ∧t0<1/4 ∧t0≤1/16 ∧
 ∀g n:ℕ,∀hs:Stable g n,∀X:G.Moduli g n (fun _=>0),
  let C:=sourceC Top A AC B W g n hs X
  ∀root:FilledPoint (sourceLift W g n hs X).group,∀t∈Ioc (0:ℝ) t0,
   positiveEigenCount (sourcePointed C root) (sourceGeometry C root).toConformalRealization
     (2*normMassConstant*t)≠⊤ ∧
   ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group (hGraph g n hs X) {e|e.val≤t}≠⊤ ∧
   (ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group (hGraph g n hs X) {e|e.val≤t}).toReal≤
     ((positiveEigenCount (sourcePointed C root) (sourceGeometry C root).toConformalRealization
       (2*normMassConstant*t)).toNat:ℝ) ∧
   ((positiveEigenCount (sourcePointed C root) (sourceGeometry C root).toConformalRealization
       (2*normMassConstant*t)).toNat:ℝ)≤
     K*((g:ℝ)+(n:ℝ)+simpleInverseSum (H:=H) X collarDelta)*Real.sqrt t:=by
 obtain ⟨K,t0,hK,ht0,ht4,ht16,h⟩:=actual_full_inverse_collar_chain
 refine ⟨K,t0,hK,ht0,ht4,ht16,?_⟩
 intro g n hs X
 dsimp only
 intro root t ht
 let C:=sourceC Top A AC B W g n hs X
 let : DiscreteTopology C.lift.group:=C.discrete
 let : IsCancelSMul C.lift.group ℍ:=C.free
 have hh:=h _ n (sourceC Top A AC B W g n hs X) g hs
   (original_source_area Top A AC B W g n hs X) (hGraph g n hs X) root t ht
 have hz:shortInverseClassSum (sourceC Top A AC B W g n hs X).lift.group
     (WP.V5.Spectral.ShortCollarSelection.source_actual_area_finite (sourceC Top A AC B W g n hs X)) collarDelta=
     simpleInverseSum (H:=H) X collarDelta:=by
   change shortInverseClassSum (sourceLift W g n hs X).group _ collarDelta=_
   exact actual_short_class_sum_eq_simple Top A AC X (sourceLift W g n hs X)
     (WP.V5.Spectral.InverseShort.source_actual_area_finite W hs X) collarDelta (min_le_right _ _)
 rw [hz] at hh
 exact hh

end WP.V5.Spectral.InverseCollarChain
