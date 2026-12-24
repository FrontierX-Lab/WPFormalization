import Papers.WP.Proof.Spectral.Supercritical.ActualRetainedJNorm.Finite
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
local instance retainedJDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance retainedJFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F₀" => physicalCut A X κ
local notation "HS₀" => physicalCut_simple A T AC o X κ hκ
local notation "HD₀" => physicalCut_disjoint A T AC o X κ hκ
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀
local notation "HS" => PrimitiveTransport.mappedFiniteCut_simple (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀ HS₀
local notation "HD" => PrimitiveTransport.mappedFiniteCut_disjoint (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀ HD₀
local notation "R" => CutComponentRealization.piece (Cuts.cut o X κ hκ)
local notation "Q" => IntrinsicULift.sourceFiniteCutPiece B hc l F₀ HS₀ HD₀


/-- The ACTUAL retained J map has the paper's sharp squared-bracket
lower mass, from genuine actual tree mass and genuine complex contraction.
The deterministic same-caller gamma-gap and retained-singleton geometry remain
transparent; no norm or contraction result is a given premise. -/
theorem actual_original_retained_J_mass_lower
    (p : Fin (T.cut o).components→ℍ) (hp : ∀c,p c∈cutOpen l.group F)
    (hY : ∀c,sourceImage B hc l F (p c)=(R c).point '' intrinsicInterior (R c).model)
    (e : ∀c,SameImageCompletionData (Q (p c) (hp c)) (R c))
    (side : Fin k→Finset (Fin (T.cut o).components))
    (hside : ∀i,(T.cut o).IsSide i (side i)) (hgen : ∀i,(T.cut o).SideGenus (side i) 0)
    (root : Fin (T.cut o).components) (hrootpos : 0<(T.cut o).genus root)
    (K tau : ℝ) (hK : 0≤K) (htau : 0<tau)
    (hcusp : ∀i,(((T.cut o).cuspSet (side i)).card:ℝ)≤K)
    (b delta : ℝ) (hb0 : 0<b) (hsmall : b≤(2*Real.exp 1)⁻¹)
    (hdelta : delta≤b/4) (hlen : ∀i,H.length (κ i)≤delta)
    (hiso : ∀i∈WP.V5.Stage1.RetainedCapBudget.retainedSourceEdges A T AC o X κ l p side
      (actualTrimmedAmbient l.group F b) b tau,
      side i={WP.RandomGeometry.PlanarCut.childEnd (T.cut o) side i})
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph l.group))
    (gamma : ℝ) (hgamma : 0<gamma) (hgamma1 : gamma≤1)
    (hgap : ∀c,originalNeumannVarianceGap (pieceGroup l.group F (p c)) (pieceDomain l.group F (p c))
      (pieceDomain_interior_nonempty l.group F (p c) (hp c)) gamma)
    (Lambda : ℝ) (hLambda : 0≤Lambda) (hsmallLambda : 52*Lambda≤gamma)
    (hbracket : 0≤Real.sqrt ((1-52*Lambda/gamma)/(1+4*b))-
      Real.sqrt ((2*K/tau+4*K*(20*Real.pi*K/(b*gamma)))*Lambda))
    (u : OrbitSurface l.group→ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable l.group u)
    (hE : WP.V5.DenseSpectral.ActualDualEnergy.energy l.group hG (hu.2.toLp u)<⊤)
    (hRayleigh : (WP.V5.DenseSpectral.ActualDualEnergy.energy l.group hG (hu.2.toLp u)).toReal≤Lambda*‖hu.2.toLp u‖^2) :
    let J:=ambientOrderedRetainedMeanMap A T AC o X κ l p hp b tau side root
    let m0:=WP.V5.Stage1.NativeRetainedStar.nativeRetainedRootMass A T AC o X κ l p side b tau
    let m:=WP.V5.Stage1.NativeRetainedStar.nativeRetainedLeafMass A T AC o X κ l p side b tau
    (Real.sqrt ((1-52*Lambda/gamma)/(1+4*b))-
      Real.sqrt ((2*K/tau+4*K*(20*Real.pi*K/(b*gamma)))*Lambda))^2*‖hu.2.toLp u‖^2≤
      WP.V5.Spectral.SupercriticalStar.starMass m0 m (fun v=>(J (hu.2.toLp u) v).re)+
      WP.V5.Spectral.SupercriticalStar.starMass m0 m (fun v=>(J (hu.2.toLp u) v).im) := by
  have hb : ∀i,H.length (κ i)<b:=fun i=>by have hh:=hlen i;linarith only [hh,hdelta,hb0]
  have hF : ∀c∈F,Classes.length l.group c<b := by
    intro c hc'
    obtain ⟨d,hd,rfl⟩:=Finset.mem_map.mp hc'
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hd
    change Classes.length l.group (primitiveEquiv (B).surface hc (B).curves l
      (A.primitiveEquiv g n X (κ i)))<b
    rw [primitiveEquiv_length,A.length_eq]
    exact hb i
  let retained:=WP.V5.Stage1.RetainedCapBudget.retainedSourceEdges A T AC o X κ l p side
    (actualTrimmedAmbient l.group F b) b tau
  let V:=Finset.univ\retained.image (WP.RandomGeometry.PlanarCut.childEnd (T.cut o) side)
  let a:=ambientCoreMeanMap A T AC o X κ l p hp b (hu.2.toLp u)
  let m:=fun v : Fin (T.cut o).components=>
    (ConvexDomain.canonicalArea (pieceGroup l.group F (p v)) (pieceDomain l.group F (p v))
      ((closedPieceAmbientMap l.group F (p v)) ⁻¹' actualTrimmedAmbient l.group F b)).toReal
  let D:=2*K/tau+4*K*(20*Real.pi*K/(b*gamma))
  let alpha:=(1-52*Lambda/gamma)/(1+4*b)
  have hD : 0≤D:=by dsimp only [D];positivity
  have hden : 0<1+4*b:=by positivity
  have ha : 0≤alpha:=div_nonneg (sub_nonneg.mpr ((div_le_one hgamma).mpr hsmallLambda)) hden.le
  have hfull : alpha*‖hu.2.toLp u‖^2≤∑v,m v*‖a v‖^2 := by
    have hm:=ActualTreeMass.actual_original_tree_mass_bound A T AC Cuts o X κ hκ l p hp hY e
      b hb0.le hb hsmall hG gamma hgamma hgamma1 hgap u hu hE
    simp only [nativeMaskedMeasure_mass] at hm
    have he:=mul_le_mul_of_nonneg_left hRayleigh (by positivity : 0≤52/gamma)
    have hnum : (1-52*Lambda/gamma)*‖hu.2.toLp u‖^2≤(1+4*b)*(∑v,m v*‖a v‖^2) := by
      change _≤(1+4*b)*(∑v,m v*‖a v‖^2)+(52/gamma)*
        (WP.V5.DenseSpectral.ActualDualEnergy.energy l.group hG (hu.2.toLp u)).toReal at hm
      simp only [div_eq_mul_inv] at hm he ⊢
      nlinarith only [hm,he]
    have hh : ((1-52*Lambda/gamma)*‖hu.2.toLp u‖^2)/(1+4*b)≤∑v,m v*‖a v‖^2 :=
      (div_le_iff₀ hden).mpr (by simpa only [mul_comm] using hnum)
    simpa only [alpha,div_mul_eq_mul_div] using hh
  have hdist : (∑v,m v*‖a v-collapseLinearMap root V a v‖^2)≤
      (D*Lambda)*‖hu.2.toLp u‖^2 := by
    rw [collapse_weighted_distance]
    have hh:=actual_original_contracted_mean_energy A T AC Cuts o X κ hκ l p hp hY e side hside hgen
      root hrootpos K tau hK htau hcusp b delta hb0 hsmall hdelta hlen hiso
      hG gamma hgamma hgamma1 hgap u hu hE
    change (∑v∈V,m v*‖a v-a root‖^2)≤D*
      (WP.V5.DenseSpectral.ActualDualEnergy.energy l.group hG (hu.2.toLp u)).toReal at hh
    exact hh.trans ((mul_le_mul_of_nonneg_left hRayleigh hD).trans_eq (by ring))
  have hl:=finite_retained_mass_lower m (fun _=>ENNReal.toReal_nonneg) a (collapseLinearMap root V a)
    ‖hu.2.toLp u‖ alpha (D*Lambda) (norm_nonneg _) ha (mul_nonneg hD hLambda) hfull hdist hbracket
  dsimp only
  rw [original_ambient_retained_mass_eq_collapsed A T AC o X κ hκ l
    (Cuts.cut o X κ hκ) p hp hY side hside b tau hF hiso root (hu.2.toLp u)]
  exact hl

end WP.V5.Stage1.ActualRetainedJNorm
