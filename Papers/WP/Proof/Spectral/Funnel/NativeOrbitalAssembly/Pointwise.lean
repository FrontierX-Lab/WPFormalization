import Papers.WP.Proof.Spectral.Funnel.NativeOrbitalAssembly.CorePartition
import Papers.WP.Proof.Spectral.Funnel.NativeOrbitalAssembly.SourceFull

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
universe u v w
open scoped UpperHalfPlane MatrixGroups Topology ENNReal
namespace WP.V5.Spectral.NativeFullAssembly
open Set WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.External WP.External.HyperbolicPacking WP.V5.Spectral
open WP.External.ShortFillingGeometry WP.External.ShortFullFillingGeometry
open WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry
open WP.V5.Spectral.NativeCoreRouting WP.V5.Spectral.NativeSLPrimitiveProof
open WP.V5.Spectral.FunnelEnergyProof WP.V5.Spectral.FunnelPingPongProof
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.V5.Stage1

variable {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ppsi}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hcA : CompleteAmbient A} {B0 : SourceBundle A hcA} {W0 : ClassicalWPSource B0}

/-- The exact original native filling function plus all actual waist
repetitions equals the literal F_s orbital at EVERY original moduli point.
All routes are derived; BG contains only the old ordinary geodesic records
on the literal fixed core, with no filling/orbital/mean field. -/
theorem source_native_filling_plus_waist_eq_model (D : ClassicalBorderedSlices W0)
    (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource D M)
    (BG : ∀s:Waist,CoreGeodesicBackground s)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics)
    (hs : WP.Stable 0 3) (x : Fin 1→ℝ) (hx : ∀i,0<x i)
    (X : G.Moduli 0 3 (carrierBoundaryLengths 2 x)) (f : ℝ→ℝ) (T : ℝ)
    (hcut : ∀a:ℝ,T < |a|→f a=0) :
    huangFillingOrbital (M.realize 0 2 1 hs x hx X) f T+
      (∑'k:ℕ,x 0*f (((k+1:ℕ):ℝ)*x 0)/Real.sinh (((k+1:ℕ):ℝ)*x 0/2))=
      actualSLFullOrbital (actualFunnelGroup ⟨x 0,hx 0⟩) f T := by
  let Gamma := sourceParabolicAtWaist (x 0) (hx 0)
  let l := literalWaistLift ⟨x 0,hx 0⟩
  let K := CoreCover.coreDomain Gamma.val.group
  let : DiscreteTopology l.group := twoParabolicSLGroup_discrete _ (source_waist_parameter_gt_two (x 0) (hx 0))
  let : IsCancelSMul l.group ℍ := twoParabolicSLGroup_free _ (source_waist_parameter_gt_two (x 0) (hx 0))
  obtain ⟨hi,hc,hconv,hgeo,o,ho,hB,hf,ep,fp,hcurve,hboundary,hfill,hp,hgen,hcusp,hbd⟩ :=
    source_native_two_cusp_core_route D M N hs x hx X
  let BR := CoreDoubleSeam.borderedGeometry l.group K hi hc hconv hgeo o ho hB hf
  let RR := CoreDoubleSeam.boundaryRealization l.group K hi hc hconv hgeo o ho hB hf
  let S := M.realize 0 2 1 hs x hx X
  obtain ⟨BC,LS,PP⟩ := BG ⟨x 0,hx 0⟩ hi hc hconv hgeo o ho hB hf
  have hSbd : S.model.boundaries=1 := by
    have h := Fintype.card_congr S.boundaryIndex
    rw [Fintype.card_fin,Fintype.card_fin] at h
    exact h.symm
  let i : Fin S.model.boundaries := S.boundaryIndex 0
  let j : Fin BR.boundaries := ⟨0,by rw [hbd];exact Nat.zero_lt_one⟩
  have hwaist : ep (S.boundary.curve i)=RR.curve j := by
    apply BC.trace_injective
    exact (hcurve (S.boundary.curve i)).2.trans
      (one_boundary_trace_image fp hboundary S.boundary RR hSbd hbd i j)
  have hlength : BR.curves.length (RR.curve j)=x 0 := by
    rw [←hwaist,(hcurve (S.boundary.curve i)).1]
    exact S.length_eq 0
  have htransport := filling_catalogue_of_primitive_equiv S.model S.boundary BR RR ep
    (fun a=>(hcurve a).1) hfill f T
  have hcore := core_filling_plus_waist_eq_full_orbital l.group K hi hc hconv hgeo o ho hB hf
    hp hbd BC LS J PC PP j f T hcut
  rw [hlength] at hcore
  have hfull := native_full_orbital_of_primitive_equiv S.model.curves BR.curves ep
    (fun a=>(hcurve a).1) f T
  have hnative : huangFillingOrbital S f T+
      (∑'k:ℕ,x 0*f (((k+1:ℕ):ℝ)*x 0)/Real.sinh (((k+1:ℕ):ℝ)*x 0/2))=
      nativeFullOrbital S.model.curves f T := by
    calc
      _ = (∑g∈(BR.curves.short T).filter (FullFilling BR RR),
          repeatedOrbitalTerm f T (BR.curves.length g))+
          (∑'k:ℕ,x 0*f (((k+1:ℕ):ℝ)*x 0)/Real.sinh (((k+1:ℕ):ℝ)*x 0/2)) := by
        exact congrArg (fun y:ℝ=>y+_) htransport
      _ = nativeFullOrbital BR.curves f T := hcore
      _ = nativeFullOrbital S.model.curves f T := hfull.symm
  exact hnative.trans (source_native_full_orbital_eq_model D M N hs x hx X f T)

end WP.V5.Spectral.NativeFullAssembly
