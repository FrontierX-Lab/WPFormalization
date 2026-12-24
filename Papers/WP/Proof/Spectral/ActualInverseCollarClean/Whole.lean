import Papers.WP.Proof.Spectral.ActualInverseCollarClean.Count

noncomputable section
set_option autoImplicit false
universe u v w z
namespace WP.V5.Spectral.InverseCollarClean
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

open WP.V5.Spectral.InverseCollarChain

/-- Exact FULL paper target, using SAME intrinsic actual PDE count only. -/
def CleanInverseCollarChainTarget : Prop :=
∃K t0:ℝ,0<K ∧0<t0 ∧t0<1/4 ∧t0≤1/16 ∧
 ∀(Gamma:SurfaceGroup)(n:ℕ)(C:LabelledCuspGeometry Gamma n),
  letI : DiscreteTopology C.lift.group:=C.discrete
  letI : IsCancelSMul C.lift.group ℍ:=C.free
  ∀g:ℕ,Stable g n→
   OrbitSurface.area C.lift.group univ=ENNReal.ofReal (2*Real.pi*(2*(g:ℝ)-2+(n:ℝ)))→
  ∀hG:PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph C.lift.group),
  ∀_root:FilledPoint C.lift.group,∀t∈Ioc (0:ℝ) t0,
   actualPositiveEigenCount C
     (2*normMassConstant*t)≠⊤ ∧
   ActualOperator.lowEnergyMeasure C.lift.group hG {e|e.val≤t}≠⊤ ∧
   (ActualOperator.lowEnergyMeasure C.lift.group hG {e|e.val≤t}).toReal≤
     ((actualPositiveEigenCount C
       (2*normMassConstant*t)).toNat:ℝ) ∧
   ((actualPositiveEigenCount C
       (2*normMassConstant*t)).toNat:ℝ)≤
     K*((g:ℝ)+(n:ℝ)+shortInverseClassSum C.lift.group
       (WP.V5.Spectral.ShortCollarSelection.source_actual_area_finite C) collarDelta)*Real.sqrt t

/-- Dirty equality helper only; no change of objects or statement. -/
lemma clean_target_eq_original : CleanInverseCollarChainTarget=FullInverseCollarChainTarget:=by
 rfl

/-- Clean-TYPE whole display: the actual PDE count is precisely the old
same-object count, so the original full proof is transported unchanged. -/
theorem actual_full_inverse_collar_chain_clean : CleanInverseCollarChainTarget:=by
 rw [clean_target_eq_original]
 exact WP.V5.Spectral.InverseCollarChain.actual_full_inverse_collar_chain

/-- Original source FULL chain, all quantifiers/constants/prefixes and
physical simple Z retained; no metric/pointed-choice enters this TYPE. -/
theorem source_full_inverse_collar_chain_clean
 {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}{H:HyperbolicCurveGeometry.{u,v,w} G}
 (Top:MulticurveTopology.{u,v,w,z} G H)(A:AmbientRealization H)(AC:AmbientCurveCompatibility A Top)
 (B:SourceBundle A AC.complete_domain)(W:ClassicalWPSource B)(hGraph:SourceGraphCertificates W):
 ∃K t0:ℝ,0<K ∧0<t0 ∧t0<1/4 ∧t0≤1/16 ∧
 ∀g n:ℕ,∀hs:Stable g n,∀X:G.Moduli g n (fun _=>0),
  let C:=sourceC Top A AC B W g n hs X
  ∀_root:FilledPoint (sourceLift W g n hs X).group,∀t∈Ioc (0:ℝ) t0,
   actualPositiveEigenCount C
     (2*normMassConstant*t)≠⊤ ∧
   ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group (hGraph g n hs X) {e|e.val≤t}≠⊤ ∧
   (ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group (hGraph g n hs X) {e|e.val≤t}).toReal≤
     ((actualPositiveEigenCount C
       (2*normMassConstant*t)).toNat:ℝ) ∧
   ((actualPositiveEigenCount C
       (2*normMassConstant*t)).toNat:ℝ)≤
     K*((g:ℝ)+(n:ℝ)+simpleInverseSum (H:=H) X collarDelta)*Real.sqrt t:=by
 obtain ⟨K,t0,hK,ht0,ht4,ht16,h⟩:=WP.V5.Spectral.InverseCollarChain.source_full_inverse_collar_chain Top A AC B W hGraph
 refine ⟨K,t0,hK,ht0,ht4,ht16,?_⟩
 intro g n hs X
 dsimp only
 intro root t ht
 have hh:=h g n hs X root t ht
 simpa only [actual_count_eq_original (sourceC Top A AC B W g n hs X) root] using hh

end WP.V5.Spectral.InverseCollarClean
