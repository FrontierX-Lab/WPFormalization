import Papers.WP.Proof.Spectral.Supercritical.OriginalCollarEnergy.PrimitiveCut
import Papers.WP.Proof.Spectral.Supercritical.ActualWeightedCoreTrace.Local

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
universe u v w z
open scoped UpperHalfPlane MatrixGroups Classical BigOperators ENNReal
namespace WP.V5.Stage1.OriginalCollarEnergy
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
local instance originalCollarDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance originalCollarFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F₀" => physicalCut A X κ
local notation "HS₀" => physicalCut_simple A T AC o X κ hκ
local notation "HD₀" => physicalCut_disjoint A T AC o X κ hκ
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀
local notation "HS" => PrimitiveTransport.mappedFiniteCut_simple (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀ HS₀
local notation "HD" => PrimitiveTransport.mappedFiniteCut_disjoint (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀ HD₀
local notation "R" => CutComponentRealization.piece (Cuts.cut o X κ hκ)
local notation "Q" => IntrinsicULift.sourceFiniteCutPiece B hc l F₀ HS₀ HD₀


/-- The full ACTUAL primitive cut catalogue, with no repeated or omitted
original edge. Injectivity is the original orbit injection. -/
def originalCutClassEquiv : Fin k≃F :=
  Equiv.ofBijective (fun i=>⟨primitiveEquiv (B).surface hc (B).curves l
    (A.primitiveEquiv g n X (κ i)),Finset.mem_map.mpr
      ⟨A.primitiveEquiv g n X (κ i),Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,rfl⟩⟩)
    ⟨fun i j hij=>T.orbit_injective o X κ hκ
      ((A.primitiveEquiv g n X).injective ((primitiveEquiv (B).surface hc (B).curves l).injective
        (congrArg Subtype.val hij))),by
      rintro ⟨c,hmem⟩
      obtain ⟨a,ha,rfl⟩:=Finset.mem_map.mp hmem
      obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp ha
      exact ⟨i,rfl⟩⟩

theorem originalCutClassEquiv_val (i : Fin k) :
    (originalCutClassEquiv A T AC o X κ hκ l i).val=
      primitiveEquiv (B).surface hc (B).curves l (A.primitiveEquiv g n X (κ i)) := rfl

/-- The original formal incidences count the TWO actual collar endpoint
observations with the genuine conductance ell/fullResistance. -/
theorem original_physical_collar_energy_nn
    (p : Fin (T.cut o).components→ℍ) (hp : ∀c,p c∈cutOpen l.group F)
    (hY : ∀c,sourceImage B hc l F (p c)=(R c).point '' intrinsicInterior (R c).model)
    (e : ∀c,SameImageCompletionData (Q (p c) (hp c)) (R c))
    (b : ℝ) (hb : ∀i,H.length (κ i)<b) (hsmall : b≤(2*Real.exp 1)⁻¹)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph l.group))
    (u : OrbitSurface l.group→ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable l.group u) :
    (∑i : Fin k,ENNReal.ofReal (conductance (H.length (κ i))
      (physicalTrimmingRadius (H.length (κ i)) b)*
      ‖originalEndpointObservation A T AC Cuts o X κ hκ l p hp e b u (i,0)-
        originalEndpointObservation A T AC Cuts o X κ hκ l p hp e b u (i,1)‖^2))≤
      WP.V5.DenseSpectral.ActualDualEnergy.energy l.group hG (hu.2.toLp u) := by
  let q:=originalCutClassEquiv A T AC o X κ hκ l
  let f:=fun c : F=>ENNReal.ofReal (conductance (Classes.length l.group c.val)
    (physicalTrimmingRadius (Classes.length l.group c.val) b)*
    ‖(∫theta,u (OrbitSurface.projection l.group ((actualPrimitiveFermiChart l.group c.val).symm
        (physicalTrimmingRadius (Classes.length l.group c.val) b,theta)))∂circleMeasure)-
     (∫theta,u (OrbitSurface.projection l.group ((actualPrimitiveFermiChart l.group c.val).symm
        (-physicalTrimmingRadius (Classes.length l.group c.val) b,theta)))∂circleMeasure)‖^2)
  have hn (i : Fin k) :
      ‖originalEndpointObservation A T AC Cuts o X κ hκ l p hp e b u (i,0)-
        originalEndpointObservation A T AC Cuts o X κ hκ l p hp e b u (i,1)‖^2=
      ‖(∫theta,u (OrbitSurface.projection l.group ((actualPrimitiveFermiChart l.group
        (primitiveEquiv (B).surface hc (B).curves l (A.primitiveEquiv g n X (κ i)))).symm
        (physicalTrimmingRadius (H.length (κ i)) b,theta)))∂circleMeasure)-
       (∫theta,u (OrbitSurface.projection l.group ((actualPrimitiveFermiChart l.group
        (primitiveEquiv (B).surface hc (B).curves l (A.primitiveEquiv g n X (κ i)))).symm
        (-physicalTrimmingRadius (H.length (κ i)) b,theta)))∂circleMeasure)‖^2 := by
    unfold originalEndpointObservation
    rw [original_catalog_radius_eq,original_catalog_radius_eq]
    have hne:=original_edge_sides_ne A T AC Cuts o X κ hκ l p hp hY e i
    generalize nativeSideSignature A T AC o X κ hκ l p hp
      ((nativeFormalSideEquiv A T AC Cuts o X κ hκ l p hp e).symm (i,0))=a at *
    generalize nativeSideSignature A T AC o X κ hκ l p hp
      ((nativeFormalSideEquiv A T AC Cuts o X κ hκ l p hp e).symm (i,1))=d at *
    cases ha : a.2 <;> cases hd : d.2 <;> simp_all [norm_sub_rev]
  have hterm (i : Fin k) : ENNReal.ofReal (conductance (H.length (κ i))
      (physicalTrimmingRadius (H.length (κ i)) b)*
      ‖originalEndpointObservation A T AC Cuts o X κ hκ l p hp e b u (i,0)-
        originalEndpointObservation A T AC Cuts o X κ hκ l p hp e b u (i,1)‖^2)=f (q i) := by
    dsimp only [f,q]
    rw [originalCutClassEquiv_val,primitiveEquiv_length,A.length_eq,hn i]
  calc
    _=∑i : Fin k,f (q i) := Finset.sum_congr rfl (fun i _=>hterm i)
    _=∑c : F,f c := q.sum_comp f
    _≤_ := by
      apply actual_primitive_cut_collar_energy l.group F HS HD b _ hsmall hG u hu
      intro a ha
      obtain ⟨d,hd,rfl⟩:=Finset.mem_map.mp ha
      obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hd
      change Classes.length l.group (primitiveEquiv (B).surface hc (B).curves l
        (A.primitiveEquiv g n X (κ i)))<b
      rw [primitiveEquiv_length,A.length_eq]
      exact hb i

/-- Real counterpart for the SAME actual physical observations, with no
orientation factor or missing zero mode in the energy object. -/
theorem original_physical_collar_energy_real
    (p : Fin (T.cut o).components→ℍ) (hp : ∀c,p c∈cutOpen l.group F)
    (hY : ∀c,sourceImage B hc l F (p c)=(R c).point '' intrinsicInterior (R c).model)
    (e : ∀c,SameImageCompletionData (Q (p c) (hp c)) (R c))
    (b : ℝ) (hb : ∀i,H.length (κ i)<b) (hsmall : b≤(2*Real.exp 1)⁻¹)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph l.group))
    (u : OrbitSurface l.group→ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable l.group u)
    (hE : WP.V5.DenseSpectral.ActualDualEnergy.energy l.group hG (hu.2.toLp u)<⊤) :
    (∑i : Fin k,conductance (H.length (κ i)) (physicalTrimmingRadius (H.length (κ i)) b)*
      ‖originalEndpointObservation A T AC Cuts o X κ hκ l p hp e b u (i,0)-
        originalEndpointObservation A T AC Cuts o X κ hκ l p hp e b u (i,1)‖^2)≤
      (WP.V5.DenseSpectral.ActualDualEnergy.energy l.group hG (hu.2.toLp u)).toReal := by
  have hh:=ENNReal.toReal_mono hE.ne
    (original_physical_collar_energy_nn A T AC Cuts o X κ hκ l p hp hY e b hb hsmall hG u hu)
  rw [ENNReal.toReal_sum (fun _ _=>ENNReal.ofReal_ne_top)] at hh
  have hkap (i : Fin k) : 0≤conductance (H.length (κ i)) (physicalTrimmingRadius (H.length (κ i)) b) :=
    (div_pos (H.length_pos _) (fullResistance_pos _
      (physicalTrimmingRadius_pos _ b (H.length_pos _) (hb i)))).le
  simpa only [ENNReal.toReal_ofReal (mul_nonneg (hkap _) (sq_nonneg _))] using hh

end WP.V5.Stage1.OriginalCollarEnergy
