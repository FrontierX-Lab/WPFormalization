import Papers.WP.Proof.Spectral.Supercritical.ActualTreeMass.Original
import Papers.WP.Proof.Spectral.Supercritical.ActualMaskMass.Source
import Papers.WP.Proof.Spectral.Supercritical.ActualWeightedCoreTrace.Global
import Papers.WP.Proof.Spectral.Supercritical.BoundaryMeanMass.Source
import Papers.WP.Proof.Spectral.Supercritical.RetainedMeanEnergy.WeightedNorm

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
universe u v w z
open scoped UpperHalfPlane MatrixGroups Classical BigOperators ENNReal
namespace WP.V5.Stage1.ActualTreeMass
open WP.V5.Stage1.OriginalCollarEnergy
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
local instance treeMassDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance treeMassFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F₀" => physicalCut A X κ
local notation "HS₀" => physicalCut_simple A T AC o X κ hκ
local notation "HD₀" => physicalCut_disjoint A T AC o X κ hκ
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀
local notation "HS" => PrimitiveTransport.mappedFiniteCut_simple (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀ HS₀
local notation "HD" => PrimitiveTransport.mappedFiniteCut_disjoint (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀ HD₀
local notation "R" => CutComponentRealization.piece (Cuts.cut o X κ hκ)
local notation "Q" => IntrinsicULift.sourceFiniteCutPiece B hc l F₀ HS₀ HD₀


/-- SAME actual surface norm controlled by its genuine masked core means
and actual closed energy. The original geodesic gamma-gap remains explicit;
no mass, trace, or extension estimate is supplied as a hypothesis. -/
theorem actual_original_tree_mass_bound
    (p : Fin (T.cut o).components→ℍ) (hp : ∀c,p c∈cutOpen l.group F)
    (hY : ∀c,sourceImage B hc l F (p c)=(R c).point '' intrinsicInterior (R c).model)
    (e : ∀c,SameImageCompletionData (Q (p c) (hp c)) (R c))
    (b : ℝ) (hb0 : 0≤b) (hb : ∀i,H.length (κ i)<b) (hsmall : b≤(2*Real.exp 1)⁻¹)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph l.group))
    (gamma : ℝ) (hgamma : 0<gamma) (hgamma1 : gamma≤1)
    (hgap : ∀c,originalNeumannVarianceGap (pieceGroup l.group F (p c)) (pieceDomain l.group F (p c))
      (pieceDomain_interior_nonempty l.group F (p c) (hp c)) gamma)
    (u : OrbitSurface l.group→ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable l.group u)
    (hE : WP.V5.DenseSpectral.ActualDualEnergy.energy l.group hG (hu.2.toLp u)<⊤) :
    ‖hu.2.toLp u‖^2≤
      (1+4*b)*(∑c : Fin (T.cut o).components,
        (nativeMaskedMeasure A T AC o X κ l p b c).real univ*
          ‖ambientCoreMeanMap A T AC o X κ l p hp b (hu.2.toLp u) c‖^2)+
      (52/gamma)*(WP.V5.DenseSpectral.ActualDualEnergy.energy l.group hG (hu.2.toLp u)).toReal := by
  let a:=ambientCoreMeanMap A T AC o X κ l p hp b (hu.2.toLp u)
  let M:=∑c : Fin (T.cut o).components,(nativeMaskedMeasure A T AC o X κ l p b c).real univ*‖a c‖^2
  let E:=(WP.V5.DenseSpectral.ActualDualEnergy.energy l.group hG (hu.2.toLp u)).toReal
  let er:=∑s : Fin k×Fin 2,
    ‖originalEndpointObservation A T AC Cuts o X κ hκ l p hp e b u s-a ((T.cut o).edgeVertex s)‖^2
  have hM : 0≤M:=Finset.sum_nonneg (fun _ _=>mul_nonneg measureReal_nonneg (sq_nonneg _))
  have hEn : 0≤E:=ENNReal.toReal_nonneg
  have htrace : b*er≤2*(4/gamma+1)*E:=
    global_original_endpoint_trace_real A T AC Cuts o X κ hκ l p hp hY e b hb0 hb hsmall
      hG gamma hgamma hgap u hu hE
  have hmeans : (∑s : Fin k×Fin 2,‖a ((T.cut o).edgeVertex s)‖^2)≤M := by
    have hh:=BoundaryMeanMass.actual_endpoint_core_means_mass_bound A T AC Cuts o X κ hκ l
      p hp e b hb0 hb hsmall (hu.2.toLp u)
    simpa only [a,M,nativeMaskedMeasure,Measure.real,Measure.restrict_apply_univ] using hh
  have hobs : (∑s : Fin k×Fin 2,‖originalEndpointObservation A T AC Cuts o X κ hκ l p hp e b u s‖^2)≤
      2*er+2*M := by
    calc
      _≤∑s : Fin k×Fin 2,2*(‖originalEndpointObservation A T AC Cuts o X κ hκ l p hp e b u s-
          a ((T.cut o).edgeVertex s)‖^2+‖a ((T.cut o).edgeVertex s)‖^2) := by
        apply Finset.sum_le_sum
        intro s _
        have hh:=RetainedMeanEnergy.norm_sub_sq_two
          (originalEndpointObservation A T AC Cuts o X κ hκ l p hp e b u s-a ((T.cut o).edgeVertex s))
          (-a ((T.cut o).edgeVertex s))
        simpa only [sub_neg_eq_add,sub_add_cancel,norm_neg] using hh
      _=2*er+2*(∑s : Fin k×Fin 2,‖a ((T.cut o).edgeVertex s)‖^2) := by
        simp only [Finset.sum_add_distrib,mul_add,←Finset.mul_sum,er]
      _≤_ := by linarith only [hmeans]
  have hremoved : (∫x in actualRemovedCollars l.group F b,‖u x‖^2∂OrbitSurface.area l.group)≤
      4*b*M+(32/gamma+16)*E := by
    have hh:=original_removed_collars_mass_bound A T AC Cuts o X κ hκ l p hp hY e b hb hsmall hG u hu hE
    have ho:=mul_le_mul_of_nonneg_left hobs (mul_nonneg (by norm_num : (0:ℝ)≤2) hb0)
    change _≤2*b*(∑s : Fin k×Fin 2,‖originalEndpointObservation A T AC Cuts o X κ hκ l p hp e b u s‖^2)+8*E at hh
    simp only [div_eq_mul_inv] at htrace ⊢
    nlinarith only [hh,ho,htrace]
  have hmask : (∫x in actualTrimmedAmbient l.group F b,‖u x‖^2∂OrbitSurface.area l.group)≤M+(4/gamma)*E := by
    have hh:=ActualMaskMass.actual_mask_mass_le_core_means_energy A T AC o X κ hκ l
      (Cuts.cut o X κ hκ) p hp hY b hb hsmall hG gamma hgamma hgap u hu hE
    have hr:=ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE.ne⟩) hh
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE.ne),
      ENNReal.toReal_ofReal hM,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity : 0≤4/gamma)] at hr
    rw [←ofReal_integral_eq_lintegral_ofReal hu.2.norm.integrable_sq.integrableOn
      (Filter.Eventually.of_forall fun _=>sq_nonneg _),ENNReal.toReal_ofReal (integral_nonneg fun _=>sq_nonneg _)] at hr
    exact hr
  have hnorm : (∫x,‖u x‖^2∂OrbitSurface.area l.group)=‖hu.2.toLp u‖^2 := by
    calc
      _=(∫x,‖(hu.2.toLp u) x‖^2∂OrbitSurface.area l.group) := by
        apply integral_congr_ae
        filter_upwards [hu.2.coeFn_toLp] with x hx
        rw [hx]
      _=_ := by
        rw [←real_inner_self_eq_norm_sq,L2.inner_def]
        simp only [real_inner_self_eq_norm_sq]
  have hsplit:=integral_add_compl (actualRemovedCollars_open l.group F b).measurableSet hu.2.norm.integrable_sq
  change (∫x in actualRemovedCollars l.group F b,‖u x‖^2∂OrbitSurface.area l.group)+
    (∫x in actualTrimmedAmbient l.group F b,‖u x‖^2∂OrbitSurface.area l.group)=_ at hsplit
  rw [hnorm] at hsplit
  have hcoeff : (36/gamma+16)*E≤(52/gamma)*E := by
    apply mul_le_mul_of_nonneg_right _ hEn
    have hi : 1≤1/gamma := (one_le_div hgamma).2 hgamma1
    simp only [div_eq_mul_inv] at hi ⊢
    linarith only [hi]
  change ‖hu.2.toLp u‖^2≤(1+4*b)*M+(52/gamma)*E
  simp only [div_eq_mul_inv] at hmask hremoved hcoeff ⊢
  nlinarith only [hsplit,hmask,hremoved,hcoeff]

end WP.V5.Stage1.ActualTreeMass
