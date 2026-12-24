import Papers.WP.Proof.Spectral.Funnel.Energy.K20ObservationComparison
import Papers.WP.Proof.Spectral.Funnel.Energy.ModelTrimmedGroundMass
import Papers.WP.Proof.Spectral.Hecke.Group.FunnelTraceRadius
import Papers.WP.Proof.Spectral.Hecke.Group.DepthFourHorocycle

/-! The actual normalized model observation of (K.20), with its ordinary
universal-cover Harnack input exposed explicitly. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

universe u v w
namespace WP.V5.Spectral.FunnelModes

open Set MeasureTheory
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.BorderedWP
open WP.External WP.External.HyperbolicPacking WP.V5.Spectral
open WP.V5.Spectral.FunnelCoreAreaProof WP.V5.Spectral.FunnelPingPongProof
open WP.V5.Spectral.NativeActualCoreProof WP.V5.Spectral.MarkedTopologyProof
open WP.V5.Spectral.FunnelEnergyProof WP.V5.Spectral.HeckeIndexTwoProof
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.CuspFourier WP.V5.Stage1.FunnelSmoothFamily
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open scoped MatrixGroups UpperHalfPlane ENNReal

/-- The upstairs positive eigenfunction Harnack estimate following from
Cheng–Yau §4, Theorem 6 on the complete product H²×ℝ. A primary source
giving a convenient explicit bound by 2 in the global limit is Munteanu,
arXiv:1106.3560, Theorem 1, in dimension three with Ricci at least −2. -/
def PositiveHyperbolicEigenfunctionHarnack : Prop :=
  ∀ (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (β : ℝ), 0 ≤ β → β ≤ 1/4 →
    ∀ (u : ActualPDE.Surface Γ→ℂ), ActualPDE.IsEigenSection Γ β u →
      (∀ p, (u p).im=0 ∧ 0 < (u p).re) →
      ∀ z q : ℍ, (u (OrbitSurface.projection Γ z)).re ≤
        Real.exp (2*dist z q)*(u (OrbitSurface.projection Γ q)).re

variable {Pψ : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Pψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc} {W : ClassicalWPSource B}

/-- The whole original pants core between the two depth-four cusp cuts
has logarithmic diameter in the actual descended hyperbolic metric. -/
theorem actual_model_trimmed_core_log_diameter (D : ClassicalBorderedSlices W)
    (F : ActualFunnelFamily) (hs : WP.Stable 0 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : Waist), 3 ≤ 2*Real.cosh (s.val/4) →
      let Γ := actualFunnelGroup s
      let _ := F.discrete s
      let _ := F.free s
      let w := 2*Real.cosh (s.val/4)
      let Λ := sourceParabolicAtWaist s.val s.property
      let K := imageDomain Γ (CoreCover.coreDomain Λ.val.group) \
        (projectedDepthFourCusp w (firstCuspFrame w) ∪ projectedDepthFourCusp w (secondCuspFrame w))
      Metric.diam K ≤ C*(1+Real.log w) := by
  have h36 : 0 ≤ Real.log 36 := Real.log_nonneg (by norm_num)
  refine ⟨2*Real.log 36+4,by linarith,?_⟩
  intro s hw
  dsimp only
  let Γ := actualFunnelGroup s
  let _ := F.discrete s
  let _ := F.free s
  let w := 2*Real.cosh (s.val/4)
  let Λ := sourceParabolicAtWaist s.val s.property
  let K := imageDomain Γ (CoreCover.coreDomain Λ.val.group) \
    (projectedDepthFourCusp w (firstCuspFrame w) ∪ projectedDepthFourCusp w (secondCuspFrame w))
  let x : Fin 1 → ℝ := fun _ => s.val
  have hx : ∀ i, 0 < x i := fun _ => s.property
  let T := W.typeData 0 3 hs
  let X := PantsDiracProof.pantsPoint (D.typeSource 0 3 hs) (carrierBoundaryLengths 2 x)
    (carrier_lengths_nonnegative 2 x hx)
  obtain ⟨rho,_⟩ := nativeSourcePoint_surjective D 0 2 1 hs x hx X
  change Metric.diam K ≤ (2*Real.log 36+4)*(1+Real.log w)
  have hLog : 0 ≤ Real.log w := Real.log_nonneg (by linarith)
  have hR : 2*(Real.log 36+2*Real.log w) ≤ (2*Real.log 36+4)*(1+Real.log w) := by
    nlinarith [mul_nonneg h36 hLog]
  refine (Metric.diam_le_of_forall_dist_le (by positivity) ?_).trans hR
  intro p hp q hq
  have hLift := actual_trimmed_core_lift_log_distance T.reference T.referencePeripheral T.pants x hx rho hw
  obtain ⟨z,hz,hdz⟩ := hLift p hp
  obtain ⟨y,hy,hdy⟩ := hLift q hq
  rw [←hz,←hy]
  apply (OrbitSurface.dist_projection_le Γ z y).trans
  have hTriangle := dist_triangle z UpperHalfPlane.I y
  rw [dist_comm UpperHalfPlane.I y] at hTriangle
  linarith

/-- The unchanged source observation on the first actual cusp annulus has
the (K.20) square-root factor and a universal power of the literal Hecke
parameter. The classical estimate is applied to the same physical
positive normalized eigenfunction used in the mass and all three end cells. -/
theorem actual_model_cusp_observation_K20
    (D : ClassicalBorderedSlices W)
    (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource D M)
    (F : ActualFunnelFamily) (hs : WP.Stable 0 3)
    (hCY : PositiveHyperbolicEigenfunctionHarnack) :
    ∃ C₀ C : ℝ, 0 < C₀ ∧ 0 < C ∧ ∀ (s : Waist), 3 ≤ 2*Real.cosh (s.val/4) →
      let Γ := actualFunnelGroup s
      let := F.discrete s
      let := F.free s
      let β := actualFunnelEnergy F s
      let k := Real.sqrt (1/4-β)
      let w := 2*Real.cosh (s.val/4)
      let A := physicalCuspAnnulus Γ (firstCuspFrame w) 4 (4*Real.exp 1)
      ∃ (u : ActualPDE.Surface Γ→ℂ) (hu : ActualPDE.IsEigenSection Γ β u),
        ‖hu.1.2.toLp u‖=1 ∧
        hu.1.2.toLp u∈PartialSpectral.eigenspace (ActualOperator.laplacian Γ (F.graph s)) β ∧
        (∀ p, (u p).im=0 ∧ 0 < (u p).re) ∧
        C₀*Real.sqrt (k/(1+s.val))*w^(-C) ≤
          (∫ p in A, (u p).re ∂ActualPDE.surfaceArea Γ)/(ActualPDE.surfaceArea Γ A).toReal := by
  refine ⟨Real.exp (-4*Real.log 36)/Real.sqrt (Real.pi+1),24,by positivity,by norm_num,?_⟩
  intro s hw
  dsimp only
  let Γ := actualFunnelGroup s
  let := F.discrete s
  let := F.free s
  let β := actualFunnelEnergy F s
  let k := Real.sqrt (1/4-β)
  let w := 2*Real.cosh (s.val/4)
  let L := Real.log 36+6*Real.log w
  let A := physicalCuspAnnulus Γ (firstCuspFrame w) 4 (4*Real.exp 1)
  let Λ := sourceParabolicAtWaist s.val s.property
  let Core := imageDomain Γ (CoreCover.coreDomain Λ.val.group)
  let x : Fin 1→ℝ := fun _=>s.val
  have hx : ∀ i,0 < x i := fun _=>s.property
  let T := W.typeData 0 3 hs
  let X := PantsDiracProof.pantsPoint (D.typeSource 0 3 hs) (carrierBoundaryLengths 2 x)
    (carrier_lengths_nonnegative 2 x hx)
  obtain ⟨rho,_⟩ := nativeSourcePoint_surjective D 0 2 1 hs x hx X
  have hw' : 2 < w := source_waist_parameter_gt_two s.val s.property
  have hw₀ : 0 < w := by linarith
  let g : Fin 2→primitiveParabolics Γ := Fin.cases
    ⟨originalAElement w,originalA_primitive_parabolic w hw'⟩
    (fun _=>⟨originalBElement w,originalB_primitive_parabolic w hw'⟩)
  let P : Fin 2→SL(2,ℝ) := Fin.cases (firstCuspFrame w) (fun _=>secondCuspFrame w)
  have hFrame : ∀ i, inFrame (P i) (g i).val=unipotent 1 ∨ inFrame (P i) (g i).val=-unipotent 1 := by
    intro i
    fin_cases i
    · exact Or.inl (firstCuspFrame_period_one w hw₀)
    · exact Or.inl (secondCuspFrame_period_one w hw₀)
  obtain ⟨u,hu,γ,hγ,hNorm,hEig,hPos,hLen,hProj,hMass⟩ :=
    actual_model_ground_trimmed_mass_bound_K20_for_frames D M N F hs s g P hFrame
  let m := (∫ p in A,(u p).re ∂ActualPDE.surfaceArea Γ)/(ActualPDE.surfaceArea Γ A).toReal
  let V := Real.exp (4*L)*m
  have hm : 0 ≤ m := div_nonneg (integral_nonneg (fun p=>(hPos p).2.le)) ENNReal.toReal_nonneg
  have hβ : 0 < β ∧ β < 1/4 := actual_funnel_energy_bounds F s
  have hk : 0 < k := Real.sqrt_pos.mpr (sub_pos.mpr hβ.2)
  have hkβ : k^2=1/4-β := Real.sq_sqrt (sub_nonneg.mpr hβ.2.le)
  have hk' : k ≤ 1/2 := by
    apply (sq_le_sq₀ hk.le (by norm_num : 0 ≤ (1:ℝ)/2)).mp
    rw [hkβ]
    nlinarith [hβ.1]
  have hu' : ActualPDE.IsEigenSection Γ (1/4-k^2) u := by
    rw [hkβ,sub_sub_cancel]
    exact hu
  have hH := hCY Γ β hβ.1.le hβ.2.le u hu hPos
  have hAnchor : ∀ t∈Ico (0:ℝ) 1, ∃ q : ℍ, dist q UpperHalfPlane.I ≤ L ∧
      OrbitSurface.projection Γ q=OrbitSurface.projection Γ
        (firstCuspFrame w • logarithmicCuspPoint 4 (by norm_num) (0,t)) := by
    intro t ht
    exact ⟨_,(depth_four_horocycle_lift_log_distance w hw t ht).1,rfl⟩
  have hVal (z : ℍ) (hz : dist z UpperHalfPlane.I ≤ L) :
      ‖u (OrbitSurface.projection Γ z)‖ ≤ V := by
    exact actual_point_le_annulus_mean_of_upstairs_harnack Γ (g 0).val (g 0).property
      (firstCuspFrame w) (hFrame 0) u k hk hk' hu' hPos hH L hAnchor z hz
  have hLog : 0 ≤ Real.log w := Real.log_nonneg (by linarith)
  have hCore : ∀ p∈Core \ (projectedDepthFourCusp w (firstCuspFrame w)∪
      projectedDepthFourCusp w (secondCuspFrame w)), ‖u p‖ ≤ V := by
    intro p hp
    obtain ⟨z,hz,hd⟩ := actual_trimmed_core_lift_log_distance T.reference T.referencePeripheral
      T.pants x hx rho hw p hp
    rw [←hz]
    exact hVal z (hd.trans (by dsimp only [L]; linarith))
  have hFerm : ∀ t∈Ico (0:ℝ) 1,
      ‖complexConjugatedFermiPullback Γ u (conjugator γ hγ) s.val (0,t)‖ ≤ V := by
    intro t _
    let z := conjugator γ hγ • fermiPoint 0 (s.val*t)
    have hz : z∈range (conjugateAxis (conjugator γ hγ)) := by
      refine ⟨s.val*t,?_⟩
      change conjugator γ hγ • axis (s.val*t)=conjugator γ hγ • fermiPoint 0 (s.val*t)
      congr 1
      apply UpperHalfPlane.ext
      apply Complex.ext <;> simp [fermiPoint,axis]
    obtain ⟨q,hq,hd⟩ := actual_funnel_boundary_lift_log_distance T.reference T.referencePeripheral
      T.pants x hx rho hw γ hγ hLen hProj _ (mem_image_of_mem _ hz)
    change ‖u (OrbitSurface.projection Γ z)‖ ≤ V
    rw [←hq]
    exact hVal q hd
  have hCusp : ∀ (i : Fin 2) (t : ℝ), t∈Ico (0:ℝ) 1 →
      ‖actualLogCuspPullback Γ u (P i) 4 (by norm_num) (0,t)‖ ≤ V := by
    intro i t ht
    have hh := depth_four_horocycle_lift_log_distance w hw t ht
    fin_cases i
    · exact hVal _ hh.1
    · exact hVal _ hh.2
  have hMass' : 1 ≤ (2*Real.pi+(s.val+1/2)/(2*k))*V^2 :=
    hMass V hCore hFerm hCusp
  refine ⟨u,hu,hNorm,hEig,hPos,?_⟩
  have hh := k20_observation_lower_of_normalized_mass s.val w k m (Real.log 36) 6
    s.property hw hk hk' hm hMass'
  change (Real.exp (-4*Real.log 36)/Real.sqrt (Real.pi+1))*
    Real.sqrt (k/(1+s.val))*w^(-(24:ℝ)) ≤ m
  simpa only [show -4*(6:ℝ) = -24 by norm_num] using hh

end WP.V5.Spectral.FunnelModes
