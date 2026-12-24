import Papers.WP.Proof.Spectral.Supercritical.RetainedCapBudget.Selection
import Papers.WP.Proof.Spectral.Supercritical.TrimmedMassRatio.Ratio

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
open WP.V5.Stage1.FermiCollar WP.V5.DenseGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}{H:HyperbolicCurveGeometry.{u,v,w} G}
    (A:AmbientRealization H)(T:MulticurveTopology.{u,v,w,z} G H)
    (AC:AmbientCurveCompatibility A T)(Cuts:ActualCutRealizationData A T AC.complete_domain)
    {g n k:ℕ}(o:T.Orbit g n k)(X:G.Moduli g n (fun _=>0))
    (kappa:Fin k→H.Primitive g n X)(ho:T.orbitMem o X kappa)
    (l:SL2Lift (sourceDeck (A.model g n X).surface))
local notation "B"=>A.model g n X
local notation "hc"=>AC.complete_domain g n X
local instance fractionDiscrete : DiscreteTopology l.group:=source_lift_discrete (B).surface l
local instance fractionFree : IsCancelSMul l.group ℍ:=source_lift_free (B).surface l
local notation "F"=>cutClasses (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l (physicalCut A X kappa)
local notation "HS"=>PrimitiveTransport.mappedFiniteCut_simple (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l (physicalCut A X kappa) (physicalCut_simple A T AC o X kappa ho)
local notation "HD"=>PrimitiveTransport.mappedFiniteCut_disjoint (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l (physicalCut A X kappa) (physicalCut_disjoint A T AC o X kappa ho)
local notation "HF"=>source_lift_finite_area (BorderedGeometry.surface (A.model g n X)) hc l
local notation "R"=>CutComponentRealization.piece (Cuts.cut o X kappa ho)

/-- Selected actual side masses, divided by the SAME total actual trimmed
area. No assertion that all retained edges are root leaves is built in. -/
def selectedNativeCapFraction (p:Fin (T.cut o).components→ℍ)
    (U:Fin k→Finset (Fin (T.cut o).components))(b tau:ℝ):ℝ:=
  selectedNativeCapMass A T AC o X kappa l p U (actualTrimmedAmbient l.group F b) b tau/
    (OrbitSurface.area l.group (actualTrimmedAmbient l.group F b)).toReal

include AC in
/-- The actual complete source has the stated type and area; full source
area preservation gives the bound for THIS same coherent SL lift. -/
lemma source_native_area_genus_lower (hg:2≤g):
    2*Real.pi*(g:ℝ)≤(OrbitSurface.area l.group univ).toReal:=by
  have harea:OrbitSurface.area l.group univ=(B).surface.area univ:=by
    have h:=(sourceIsometry_area (B).surface hc l).measure_preimage (s:=univ) MeasurableSet.univ
    simpa only [preimage_univ] using h
  have ht:=A.topology g n X
  have he:=(B).euler_eq
  rw [ht.1,ht.2,A.cusped] at he
  have hneg:g≤(B).negativeEuler:=by omega
  rw [harea,(B).gauss_bonnet,ENNReal.toReal_ofReal (by positivity)]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hneg) (by positivity)

include o ho in
/-- The denominator is genuinely at least pi*g: this is the actual full
trimming estimate plus full source area, not a retained-mass premise. -/
lemma source_native_trimmed_area_genus_lower (hg:2≤g)(b delta:ℝ)(hb0:0≤b)
    (hsmall:b≤(2*Real.exp 1)⁻¹)(hbpi:b≤Real.pi/3)
    (hlen:∀e,H.length (kappa e)≤delta)(hdelta:delta≤b/4):
    Real.pi*(g:ℝ)≤(OrbitSurface.area l.group (actualTrimmedAmbient l.group F b)).toReal:=by
  have hlenF:∀c∈F,Classes.length l.group c<b:=by
    intro c hcF
    obtain ⟨gamma,hgamma,rfl⟩:=Finset.mem_map.mp hcF
    obtain ⟨e,_,rfl⟩:=Finset.mem_image.mp hgamma
    simp only [Equiv.toEmbedding_apply]
    rw [CoherentLift.primitiveEquiv_length,A.length_eq]
    have he:=H.length_pos (kappa e)
    have hl:=hlen e
    linarith
  have hr:=TrimmedMassRatio.actual_trimmed_total_area_ratio l.group F HS HD HF b hb0 hlenF hsmall
  have hA:=TrimmedMassRatio.actual_total_area_toReal_pos l.group HF
  have hhalf:(1:ℝ)/2≤1-3*b/(2*Real.pi):=by
    have hh:3*b/(2*Real.pi)≤1/2:=(div_le_iff₀ (mul_pos (by norm_num) Real.pi_pos)).mpr (by linarith)
    linarith
  have hmass:= (le_div_iff₀ hA).mp (hhalf.trans hr.1)
  have hbase:=source_native_area_genus_lower A T AC X l hg
  nlinarith

/-- Genuine selected native fraction is controlled by the original
measurable eligible-waist statistic on THIS same X. Zero cuts are retained. -/
theorem actual_selected_native_cap_fraction_le
    (hg:2≤g)(p:Fin (T.cut o).components→ℍ)(hp:∀c,p c∈cutOpen l.group F)
    (hY:∀c,sourceImage B hc l F (p c)=(R c).point '' intrinsicInterior (R c).model)
    (U:Fin k→Finset (Fin (T.cut o).components))(b tau delta:ℝ)(hb0:0≤b)
    (hsmall:b≤(2*Real.exp 1)⁻¹)(hbpi:b≤Real.pi/3)(hdelta:delta≤b/4)
    (hlen:∀e,H.length (kappa e)≤delta)
    (hside:∀e,(T.cut o).IsSide e (U e))(hgen:∀e,(T.cut o).SideGenus (U e) 0)
    (hlabel:∀e,H.planarSide (kappa e)=some ((T.cut o).cuspSet (U e))):
    selectedNativeCapFraction A T AC o X kappa l p U b tau≤
      EligibleCapMass.eligibleCapAreaBudget H X tau/(Real.pi*(g:ℝ)):=by
  have hden:=source_native_trimmed_area_genus_lower A T AC o X kappa ho l hg b delta hb0 hsmall hbpi hlen hdelta
  have hgp:0<(g:ℝ):=by exact_mod_cast (show 0<g by omega)
  have hpos:0<Real.pi*(g:ℝ):=mul_pos Real.pi_pos hgp
  have hnum:0≤ selectedNativeCapMass A T AC o X kappa l p U (actualTrimmedAmbient l.group F b) b tau:=by
    exact Finset.sum_nonneg (fun e _=>nativeSideMass_nonneg A T AC o X kappa l p (U e) _)
  unfold selectedNativeCapFraction
  calc
    _≤ selectedNativeCapMass A T AC o X kappa l p U (actualTrimmedAmbient l.group F b) b tau/(Real.pi*(g:ℝ)):=
      div_le_div_of_nonneg_left hnum hpos hden
    _≤_:=div_le_div_of_nonneg_right
      (actual_selected_native_cap_mass_le A T AC Cuts o X kappa ho l p hp hY U _ b tau delta hdelta hlen hside hgen hlabel) hpos.le

end WP.V5.Stage1.RetainedCapBudget
