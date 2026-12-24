import Papers.WP.Proof.Spectral.Supercritical.ActualRetainedJNorm.Source
import Papers.WP.Proof.Spectral.Supercritical.RetainedMeanEnergy.Native
import Papers.WP.Proof.Spectral.Supercritical.OriginalCollarEnergy.Contraction
import Papers.WP.Proof.Spectral.Supercritical.ActualTreeMass.Source
import Papers.WP.Proof.Spectral.Supercritical.ActualRetainedMeanMass.Native

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
universe u v w z
open scoped UpperHalfPlane MatrixGroups Classical BigOperators ENNReal
namespace WP.V5.Stage1.ActualRetainedJNorm
open WP.V5.Stage1.OriginalCollarEnergy WP.V5.Stage1.ActualRetainedMeanMass
open WP.V5.Stage1.ActualWeightedCoreTrace
open WP.V5.Stage1.OriginalNativeSidePairs WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets WP.V5.Stage1.ActualCoreMean
open WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.ActualNativeCoreTrace WP.V5.Stage1.OriginalNativeMassPartition WP.V5.Stage1.OriginalNativeBoundarySlots MeasureTheory Set WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortIntrinsicCompletionGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.Stage1.CoherentLift WP.V5.PreassignedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
  (AC : AmbientCurveCompatibility A T)
  (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n k : ℕ} (o : T.Orbit g n k) (X : G.Moduli g n (fun _=>0))
  (κ : Fin k→H.Primitive g n X) (hκ : T.orbitMem o X κ)
  (l : SL2Lift (sourceDeck (A.model g n X).surface))
local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local instance retainedEnergyDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance retainedEnergyFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F₀" => physicalCut A X κ
local notation "HS₀" => physicalCut_simple A T AC o X κ hκ
local notation "HD₀" => physicalCut_disjoint A T AC o X κ hκ
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀
local notation "HS" => PrimitiveTransport.mappedFiniteCut_simple (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀ HS₀
local notation "HD" => PrimitiveTransport.mappedFiniteCut_disjoint (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀ HD₀
local notation "R" => CutComponentRealization.piece (Cuts.cut o X κ hκ)
local notation "Q" => IntrinsicULift.sourceFiniteCutPiece B hc l F₀ HS₀ HD₀


/-- Physical J-energy with BOTH formerly supplied analytic estimates
proved from SAME actual collars and core traces. The literal retained parent
identity is stated separately from singleton-side isolation. -/
theorem actual_original_retained_J_energy
    (p : Fin (T.cut o).components→ℍ) (hp : ∀c,p c∈cutOpen l.group F)
    (hY : ∀c,sourceImage B hc l F (p c)=(R c).point '' intrinsicInterior (R c).model)
    (e : ∀c,SameImageCompletionData (Q (p c) (hp c)) (R c))
    (side : Fin k→Finset (Fin (T.cut o).components))
    (hside : ∀i,(T.cut o).IsSide i (side i)) (hgen : ∀i,(T.cut o).SideGenus (side i) 0)
    (root : Fin (T.cut o).components)
    (K tau : ℝ) (hK : 0≤K) (htau : 0<tau)
    (hcusp : ∀i,(((T.cut o).cuspSet (side i)).card:ℝ)≤K)
    (b delta : ℝ) (hb0 : 0<b) (hsmall : b≤(2*Real.exp 1)⁻¹)
    (hdelta : delta≤b/4) (hlen : ∀i,H.length (κ i)≤delta)
    (hparent : ∀i∈WP.V5.Stage1.RetainedCapBudget.retainedSourceEdges A T AC o X κ l p side
      (actualTrimmedAmbient l.group F b) b tau,
      WP.RandomGeometry.PlanarCut.parentEnd (T.cut o) side i=root)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph l.group))
    (gamma : ℝ) (hgamma : 0<gamma) (hgamma1 : gamma≤1)
    (hgap : ∀c,originalNeumannVarianceGap (pieceGroup l.group F (p c)) (pieceDomain l.group F (p c))
      (pieceDomain_interior_nonempty l.group F (p c) (hp c)) gamma)
    (u : OrbitSurface l.group→ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable l.group u)
    (hE : WP.V5.DenseSpectral.ActualDualEnergy.energy l.group hG (hu.2.toLp u)<⊤) :
    let J:=ambientOrderedRetainedMeanMap A T AC o X κ l p hp b tau side root
    let kap:=WP.V5.Stage1.NativeRetainedStar.nativeRetainedConductance A T AC o X κ l p side b tau
    WP.V5.Spectral.SupercriticalStar.starEnergy kap (fun v=>(J (hu.2.toLp u) v).re)+
      WP.V5.Spectral.SupercriticalStar.starEnergy kap (fun v=>(J (hu.2.toLp u) v).im)≤
      (1+Real.sqrt (2*tau*(20*Real.pi*K/(b*gamma))))^2*
        (WP.V5.DenseSpectral.ActualDualEnergy.energy l.group hG (hu.2.toLp u)).toReal := by
  let Ecut:=WP.V5.Stage1.RetainedCapBudget.retainedSourceEdges A T AC o X κ l p side
    (actualTrimmedAmbient l.group F b) b tau
  let obs:=originalEndpointObservation A T AC Cuts o X κ hκ l p hp e b u
  let a:=ambientCoreMeanMap A T AC o X κ l p hp b (hu.2.toLp u)
  let pp:=fun i : Fin k=>if (T.cut o).edgeVertex (i,0)∈side i then obs (i,1) else obs (i,0)
  let qq:=fun i : Fin k=>if (T.cut o).edgeVertex (i,0)∈side i then obs (i,0) else obs (i,1)
  let kap:=fun i : Fin k=>conductance (H.length (κ i)) (physicalTrimmingRadius (H.length (κ i)) b)
  let W:=fun i : Fin k=>WP.V5.Stage1.RetainedCapBudget.nativeSideMass A T AC o X κ l p (side i)
    (actualTrimmedAmbient l.group F b)
  let E0:=(WP.V5.DenseSpectral.ActualDualEnergy.energy l.group hG (hu.2.toLp u)).toReal
  have hb : ∀i,H.length (κ i)<b:=fun i=>by have hh:=hlen i;linarith only [hh,hdelta,hb0]
  have hn (i : Fin k) : ‖pp i-qq i‖^2=‖obs (i,0)-obs (i,1)‖^2 := by
    by_cases h:(T.cut o).edgeVertex (i,0)∈side i <;> simp only [pp,qq,h,ite_true,ite_false,norm_sub_rev]
  have ht (i : Fin k) (hi : i∈Ecut) :
      (‖pp i-a root‖^2+‖qq i-a (WP.RandomGeometry.PlanarCut.childEnd (T.cut o) side i)‖^2)=
        (‖obs (i,0)-a ((T.cut o).edgeVertex (i,0))‖^2+‖obs (i,1)-a ((T.cut o).edgeVertex (i,1))‖^2) := by
    rw [←hparent i hi]
    by_cases h:(T.cut o).edgeVertex (i,0)∈side i <;>
      simp only [pp,qq,WP.RandomGeometry.PlanarCut.parentEnd,WP.RandomGeometry.PlanarCut.childEnd,h,ite_true,ite_false,add_comm]
  have hkap (i : Fin k) : 0≤kap i:=
    (div_pos (H.length_pos _) (fullResistance_pos _ (physicalTrimmingRadius_pos _ b (H.length_pos _) (hb i)))).le
  have hW (i : Fin k) : 0≤W i:=by unfold W WP.V5.Stage1.RetainedCapBudget.nativeSideMass;positivity
  have hc0 : (∑j : Fin Ecut.card,kap (WP.V5.Stage1.NativeRetainedStar.selectedEdge Ecut j)*
      ‖pp (WP.V5.Stage1.NativeRetainedStar.selectedEdge Ecut j)-qq (WP.V5.Stage1.NativeRetainedStar.selectedEdge Ecut j)‖^2)≤E0 := by
    rw [WP.V5.Stage1.NativeRetainedStar.selectedEdge_sum Ecut (fun i=>kap i*‖pp i-qq i‖^2)]
    calc
      _≤∑i : Fin k,kap i*‖pp i-qq i‖^2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _=>mul_nonneg (hkap i) (sq_nonneg _))
      _≤_ := by
        simp only [hn]
        exact original_physical_collar_energy_real A T AC Cuts o X κ hκ l p hp hY e b hb hsmall hG u hu hE
  have ht0 : (∑j : Fin Ecut.card,W (WP.V5.Stage1.NativeRetainedStar.selectedEdge Ecut j)*
      (‖pp (WP.V5.Stage1.NativeRetainedStar.selectedEdge Ecut j)-a root‖^2+
       ‖qq (WP.V5.Stage1.NativeRetainedStar.selectedEdge Ecut j)-
        a (WP.RandomGeometry.PlanarCut.childEnd (T.cut o) side (WP.V5.Stage1.NativeRetainedStar.selectedEdge Ecut j))‖^2))≤
      (20*Real.pi*K/(b*gamma))*E0 := by
    rw [WP.V5.Stage1.NativeRetainedStar.selectedEdge_sum Ecut (fun i=>W i*
      (‖pp i-a root‖^2+‖qq i-a (WP.RandomGeometry.PlanarCut.childEnd (T.cut o) side i)‖^2))]
    calc
      _=∑i∈Ecut,W i*(‖obs (i,0)-a ((T.cut o).edgeVertex (i,0))‖^2+
          ‖obs (i,1)-a ((T.cut o).edgeVertex (i,1))‖^2) := Finset.sum_congr rfl (fun i hi=>congrArg (fun t=>W i*t) (ht i hi))
      _≤∑i : Fin k,W i*(‖obs (i,0)-a ((T.cut o).edgeVertex (i,0))‖^2+
          ‖obs (i,1)-a ((T.cut o).edgeVertex (i,1))‖^2) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _=>
          mul_nonneg (hW i) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
      _≤_:=actual_original_weighted_endpoint_trace A T AC Cuts o X κ hκ l p hp hY e side hside hgen
        K hK hcusp b hb0 hb hsmall hG gamma hgamma hgamma1 hgap u hu hE
  exact RetainedMeanEnergy.actual_retained_mean_energy_bound A T AC o X κ l p hp side root b delta tau
    (20*Real.pi*K/(b*gamma)) E0 hdelta hlen htau (by positivity) ENNReal.toReal_nonneg (hu.2.toLp u)
    (fun j=>pp (WP.V5.Stage1.NativeRetainedStar.selectedEdge Ecut j))
    (fun j=>qq (WP.V5.Stage1.NativeRetainedStar.selectedEdge Ecut j)) hc0 ht0

end WP.V5.Stage1.ActualRetainedJNorm
