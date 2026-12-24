import Papers.WP.Proof.Spectral.Supercritical.ActualTreeMass.Assembly
import Papers.WP.Proof.Spectral.Supercritical.OriginalCollarEnergy.Original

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
local instance treeOriginalDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance treeOriginalFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F₀" => physicalCut A X κ
local notation "HS₀" => physicalCut_simple A T AC o X κ hκ
local notation "HD₀" => physicalCut_disjoint A T AC o X κ hκ
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀
local notation "HS" => PrimitiveTransport.mappedFiniteCut_simple (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀ HS₀
local notation "HD" => PrimitiveTransport.mappedFiniteCut_disjoint (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀ HD₀
local notation "R" => CutComponentRealization.piece (Cuts.cut o X κ hκ)
local notation "Q" => IntrinsicULift.sourceFiniteCutPiece B hc l F₀ HS₀ HD₀


/-- The actual primitive-collar assembly reindexed by EVERY original
formal incidence, with the correct opposite-radius observations. -/
theorem original_removed_collars_mass_bound
    (p : Fin (T.cut o).components→ℍ) (hp : ∀c,p c∈cutOpen l.group F)
    (hY : ∀c,sourceImage B hc l F (p c)=(R c).point '' intrinsicInterior (R c).model)
    (e : ∀c,SameImageCompletionData (Q (p c) (hp c)) (R c))
    (b : ℝ) (hb : ∀i,H.length (κ i)<b) (hsmall : b≤(2*Real.exp 1)⁻¹)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph l.group))
    (u : OrbitSurface l.group→ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable l.group u)
    (hE : WP.V5.DenseSpectral.ActualDualEnergy.energy l.group hG (hu.2.toLp u)<⊤) :
    (∫x in actualRemovedCollars l.group F b,‖u x‖^2∂OrbitSurface.area l.group)≤
      2*b*(∑s : Fin k×Fin 2,‖originalEndpointObservation A T AC Cuts o X κ hκ l p hp e b u s‖^2)+
      8*(WP.V5.DenseSpectral.ActualDualEnergy.energy l.group hG (hu.2.toLp u)).toReal := by
  let q:=originalCutClassEquiv A T AC o X κ hκ l
  let f:=fun c : F=>(‖∫theta,u (OrbitSurface.projection l.group ((actualPrimitiveFermiChart l.group c.val).symm
      (physicalTrimmingRadius (Classes.length l.group c.val) b,theta)))∂circleMeasure‖^2)+
    (‖∫theta,u (OrbitSurface.projection l.group ((actualPrimitiveFermiChart l.group c.val).symm
      (-physicalTrimmingRadius (Classes.length l.group c.val) b,theta)))∂circleMeasure‖^2)
  have hsum : (∑s : Fin k×Fin 2,‖originalEndpointObservation A T AC Cuts o X κ hκ l p hp e b u s‖^2)=
      ∑c:F,f c := by
    rw [Fintype.sum_prod_type]
    calc
      _=∑i : Fin k,f (q i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Fin.sum_univ_two]
        dsimp only [f,q]
        rw [originalCutClassEquiv_val,primitiveEquiv_length,A.length_eq]
        exact original_edge_endpoint_sum A T AC Cuts o X κ hκ l p hp hY e b i
          (fun r=>‖∫theta,u (OrbitSurface.projection l.group ((actualPrimitiveFermiChart l.group
            (primitiveEquiv (B).surface hc (B).curves l (A.primitiveEquiv g n X (κ i)))).symm
              (r,theta)))∂circleMeasure‖^2)
      _=_:=q.sum_comp f
  rw [hsum]
  apply actual_removed_collars_mass_bound l.group F HS HD b _ hsmall hG u hu hE
  intro a ha
  obtain ⟨d,hd,rfl⟩:=Finset.mem_map.mp ha
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hd
  change Classes.length l.group (primitiveEquiv (B).surface hc (B).curves l
    (A.primitiveEquiv g n X (κ i)))<b
  rw [primitiveEquiv_length,A.length_eq]
  exact hb i

end WP.V5.Stage1.ActualTreeMass
