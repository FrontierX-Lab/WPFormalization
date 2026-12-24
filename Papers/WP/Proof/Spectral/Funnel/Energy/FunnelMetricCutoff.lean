import Papers.WP.Proof.Spectral.Funnel.Energy.FunnelMetricTail
import Papers.WP.Proof.Spectral.Funnel.Energy.NativeFunnelCut

/-! The actual Appendix K cutoff is a function of the surface distance to
its convex core. Its vector belongs to the specified closed Laplacian. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w

namespace WP.V5.Spectral.FunnelModes

open Set Metric MeasureTheory Filter
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.External WP.External.HyperbolicPacking
open WP.V5.Spectral.FunnelPingPongProof WP.V5.Spectral.FunnelEnergyProof
open WP.V5.Spectral.FunnelSmallSpectrumProof WP.V5.Spectral.NativeCoreFrontierProof
open WP.V5.Spectral.NativeCorePI1Proof
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.MovingArea
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge Axial Axial.Classification ConvexDomain
open scoped UpperHalfPlane MatrixGroups ENNReal InnerProductSpace _root_.Topology

/-- The radial cutoff keeps its precise physical interpretation across the
funnel seam and on the entire original core, including its cusp ends. -/
theorem actualFunnelRadialCutoff_eq_distance_to_core
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set ℍ) (hc : IsClosed C) (hconv : GeodesicallyConvex C) (hInv : Invariant Γ C)
    (o : ℍ) (ho : o ∈ interior C) (γ : Γ)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hAxis : range (conjugateAxis (conjugator γ hγ)) ⊆ frontier C)
    (hSide : ((conjugator γ hγ)⁻¹ • o).re < 0)
    (hCover : (imageDomain Γ C)ᶜ ⊆ OrbitSurface.projection Γ ''
      ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm '' (Ioi (0 : ℝ) ×ˢ Ico (0 : ℝ) 1)))
    (hInj : InjOn (OrbitSurface.projection Γ)
      ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm '' (Ioi (0 : ℝ) ×ˢ Ico (0 : ℝ) 1)))
    (χ : ℝ → ℝ) (hχ : χ 0 = 1) (p : ActualPDE.Surface Γ) :
    actualFunnelRadialCutoff Γ γ hγ χ p = χ (infDist p (imageDomain Γ C)) := by
  let e := axialFermiChart (γ : SL(2, ℝ)) hγ
  let S := Ioi (0 : ℝ) ×ˢ Ico (0 : ℝ) 1
  let fetch (q : S) := OrbitSurface.projection Γ (e.symm q.val)
  have hEq (x : ℝ × ℝ) (hx : 0 < x.1) :
      infDist (OrbitSurface.projection Γ (e.symm x)) (imageDomain Γ C) = x.1 := by
    have hx' : 0 < (e (e.symm x)).1 := by rwa [e.apply_symm_apply]
    have h := exterior_fermi_radial_eq_quotient_infDist_core Γ C hc hconv hInv o ho γ hγ
      hAxis hSide (e.symm x) hx'
    change _ = (e (e.symm x)).1 at h
    simpa only [e.apply_symm_apply] using h
  by_cases hp : p ∈ imageDomain Γ C
  · have hDist := infDist_zero_of_mem hp
    rw [hDist,hχ]
    change Function.extend fetch (fun q : S => χ q.val.1) (fun _ => 1) p = 1
    apply Function.extend_apply'
    rintro ⟨q,rfl⟩
    change infDist (OrbitSurface.projection Γ (e.symm q.val)) (imageDomain Γ C) = 0 at hDist
    rw [hEq q.val q.property.1] at hDist
    exact q.property.1.ne' hDist
  · obtain ⟨_,⟨q,hq,rfl⟩,rfl⟩ := hCover hp
    have hq' : 0 < (e (e.symm q)).1 := by rw [e.apply_symm_apply]; exact hq.1
    rw [hEq q hq.1]
    have h := actualFunnelRadialCutoff_pullback Γ γ hγ χ hInj (e.symm q) hq'
    change actualFunnelRadialCutoff Γ γ hγ χ (OrbitSurface.projection Γ (e.symm q)) = χ (e (e.symm q)).1 at h
    simpa only [e.apply_symm_apply] using h

/-- A physical radial cutoff in the actual closed Laplacian domain. The
scalar profile is evaluated at the metric distance to the same core. -/
def GroundMetricFunnelCutAt (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (Q : Set (ActualPDE.Surface Γ)) (hGraphF : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (u : ActualPDE.Surface Γ → ℂ) (β k s R l : ℝ) : Prop :=
    let Lap := ActualOperator.laplacian Γ hGraphF
    let C₀ := 4 * Real.sqrt 40 * uniformFunnelCutoffConstant
    ∃ χ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧
      (∀ r, 0 ≤ χ r ∧ χ r ≤ 1) ∧ (∀ r ≤ R, χ r = 1) ∧ (∀ r ≥ R+l, χ r = 0) ∧
      (∀ r, |deriv χ r| ≤ C₀/l) ∧ (∀ r, |deriv (deriv χ) r| ≤ C₀/l^2) ∧
      let w (z : ActualPDE.Surface Γ) := χ (infDist z Q) • u z
      (∀ z ∈ Q, w z = u z) ∧
      tsupport w ⊆ {z | infDist z Q ≤ R+l} ∧
      OrbitSurface.area Γ (tsupport w) ≤ ENNReal.ofReal (2*Real.pi) + ENNReal.ofReal (s*Real.sinh (R+l)) ∧
      ∃ (hw : MemLp w 2 (OrbitSurface.area Γ)) (X : Lap.domain),
        X.val = hw.toLp w ∧
        ‖Lap X - β • X.val‖ ≤ C₀*l⁻¹^2*Real.exp (-k*(R-l)) ∧
        0 < ‖X.val‖^2 ∧
        (inner ℂ X.val (Lap X)).re / ‖X.val‖^2 - β ≤
          C₀*l⁻¹^2*Real.exp (-2*k*R)/(1-Real.exp (-2*k*R))

private theorem normalized_ground_funnel_metric_cut_of_eigenspace
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set ℍ) (hc : IsClosed C) (hconv : GeodesicallyConvex C) (hInv : Invariant Γ C)
    (o : ℍ) (ho : o ∈ interior C) (γ : Γ)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hAxis : range (conjugateAxis (conjugator γ hγ)) ⊆ frontier C)
    (hSide : ((conjugator γ hγ)⁻¹ • o).re < 0)
    (hCover : (imageDomain Γ C)ᶜ ⊆ OrbitSurface.projection Γ ''
      ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm '' (Ioi (0 : ℝ) ×ˢ Ico (0 : ℝ) 1)))
    (hInj : InjOn (OrbitSurface.projection Γ)
      ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm '' (Ioi (0 : ℝ) ×ˢ Ico (0 : ℝ) 1)))
    (hGraphF : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (u : ActualPDE.Surface Γ → ℂ) (β k s : ℝ) (hk : 0 < k)
    (hCut : NormalizedGroundFunnelCut Γ u β k γ hγ)
    (hArea : GroundFunnelCutoffSupportBound Γ u s γ hγ)
    (R l : ℝ) (hl : 0<l) (hR : l≤R) :
    GroundMetricFunnelCutAt Γ (imageDomain Γ C) hGraphF u β k s R l := by
  unfold GroundMetricFunnelCutAt
  let Q := imageDomain Γ C
  let Lap := ActualOperator.laplacian Γ hGraphF
  let C₀ := 4 * Real.sqrt 40 * uniformFunnelCutoffConstant
  have hR₀ : 0 ≤ R := hl.le.trans hR
  obtain ⟨χ,hSm,hB,hNear,hFar,hD₁,hD₂,hw,d,hGraph,hRes,hPosW,hRay⟩ :=
    hCut R l hl hR
  let w (z : ActualPDE.Surface Γ) := χ (infDist z Q) • u z
  have hSame : (fun z : ActualPDE.Surface Γ => actualFunnelRadialCutoff Γ γ hγ χ z • u z) = w := by
    funext z
    change _ = χ (infDist z Q) • u z
    rw [actualFunnelRadialCutoff_eq_distance_to_core Γ C hc
      hconv hInv o ho γ hγ hAxis hSide hCover hInj χ (hNear 0 hR₀) z]
  have hSupp : tsupport w ⊆ {z | infDist z Q ≤ R+l} := by
    have hclosed : IsClosed {z : ActualPDE.Surface Γ | infDist z Q ≤ R+l} :=
      isClosed_le (continuous_infDist_pt Q) continuous_const
    apply closure_minimal _ hclosed
    intro z hz
    change infDist z Q ≤ R+l
    by_contra hNot
    have hzero : w z = 0 := by
      dsimp only [w]
      rw [hFar (infDist z Q) (le_of_lt (lt_of_not_ge hNot)),zero_smul]
    exact hz hzero
  have hAreaW := hArea (R+l) (add_nonneg hR₀ hl.le) χ hFar
  dsimp only at hAreaW
  rw [hSame] at hAreaW
  have hw' : MemLp w 2 (OrbitSurface.area Γ) := by
    rw [←hSame]
    exact hw
  let V := hw'.toLp w
  let W := hw.toLp (fun z => actualFunnelRadialCutoff Γ γ hγ χ z • u z)
  have hW : W = V := by
    apply Lp.ext
    filter_upwards [hw.coeFn_toLp,hw'.coeFn_toLp] with z hz hz'
    change W z = V z
    exact hz.trans ((congrFun hSame z).trans hz'.symm)
  have hGraph' : (V,d) ∈ Lap.graph := by
    rw [←hW,ActualOperator.laplacian_graph]
    exact hGraph
  obtain ⟨X,hX,hD⟩ := (LinearPMap.mem_graph_iff Lap).mp hGraph'
  have hCore (z : ActualPDE.Surface Γ) (hz : z ∈ Q) : w z = u z := by
    dsimp only [w]
    rw [infDist_zero_of_mem hz,hNear 0 hR₀,one_smul]
  have hRpos : 0 ≤ C₀*l⁻¹^2 := by
    dsimp only [C₀]
    exact mul_nonneg (mul_nonneg (by positivity) uniformFunnelCutoffConstant_pos.le) (sq_nonneg _)
  have hExpo : Real.exp (-k*R) ≤ Real.exp (-k*(R-l)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (sub_le_self R hl.le) (neg_nonpos.mpr hk.le))
  have hRes' : ‖Lap X - β • X.val‖ ≤ C₀*l⁻¹^2*Real.exp (-k*(R-l)) := by
    rw [hD,hX,←hW]
    exact hRes.trans (mul_le_mul_of_nonneg_left hExpo hRpos)
  have hPos' : 0 < ‖X.val‖^2 := by
    rw [hX,←hW]
    exact hPosW
  have hRay' : (inner ℂ X.val (Lap X)).re / ‖X.val‖^2 - β ≤
      C₀*l⁻¹^2*Real.exp (-2*k*R)/(1-Real.exp (-2*k*R)) := by
    rw [hD,hX,←hW]
    exact hRay
  exact ⟨χ,hSm,hB,hNear,hFar,hD₁,hD₂,hCore,hSupp,hAreaW,hw',X,hX,hRes',hPos',hRay'⟩

variable {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ppsi}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B0 : SourceBundle A hc} {W0 : ClassicalWPSource B0}

/-- On one original normalized ground state, (K.13) gives the exact
outward mode equation and (K.14) its true metric mass tail. The same state
has the cutoffs of (K.15)–(K.16) in the actual operator domain, with both
complete cusps retained and the full physical support bound. -/
theorem actual_model_ground_metric_cut_K13_K16 (D : ClassicalBorderedSlices W0)
    (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource D M)
    (F : ActualFunnelFamily) (hs : WP.Stable 0 3) (s : Waist) :
    let Γ := actualFunnelGroup s
    let := F.discrete s
    let := F.free s
    let β := actualFunnelEnergy F s
    let k := Real.sqrt (1 / 4 - β)
    let C := imageDomain Γ (CoreCover.coreDomain (sourceParabolicAtWaist s.val s.property).val.group)
    let Lap := ActualOperator.laplacian Γ (F.graph s)
    ∃ (u : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsEigenSection Γ β u)
      (c : Classes.Primitive Γ) (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|),
      ‖hu.1.2.toLp u‖ = 1 ∧
      hu.1.2.toLp u ∈ PartialSpectral.eigenspace Lap β ∧
      (∀ p, (u p).im = 0 ∧ 0 < (u p).re) ∧
      translationLength (γ : SL(2, ℝ)) = s.val ∧
      OrbitSurface.projection Γ '' range (conjugateAxis (conjugator γ hγ)) = Classes.trace Γ c ∧
      Classes.trace Γ c = frontier C ∧
      (∀ (m : ℤ) (r : ℝ),
        let v := complexConjugatedFermiPullback Γ u (conjugator γ hγ) s.val
        let b := fun t => Real.sqrt (s.val * Real.cosh t) • actualRadialCoefficient v m t;
        -deriv (deriv b) r + (k^2 + (1/4+4*Real.pi^2*(m:ℝ)^2/s.val^2)/Real.cosh r^2) • b r = 0) ∧
      (∀ R ≥ 0, (∫ z in {z | R ≤ infDist z C}, ‖u z‖ ^ 2 ∂OrbitSurface.area Γ) ≤ Real.exp (-2*k*R)) ∧
      ∀ R l : ℝ, 0 < l → l ≤ R → GroundMetricFunnelCutAt Γ C (F.graph s) u β k s.val R l := by
  let Γ := actualFunnelGroup s
  let := F.discrete s
  let := F.free s
  let β := actualFunnelEnergy F s
  let k := Real.sqrt (1 / 4 - β)
  let Λ := sourceParabolicAtWaist s.val s.property
  let C := CoreCover.coreDomain Λ.val.group
  let Q := imageDomain Γ C
  let Lap := ActualOperator.laplacian Γ (F.graph s)
  obtain ⟨u,hu,c,γ,hγ,hnorm,hEig,hPos,hLen,hProj,hTrace,hInj,hCover,o,ho,hSide⟩ :=
    actual_model_ground_funnel_geometry D M N F hs s
  have hGap : β < 1/4 := (actual_funnel_energy_bounds F s).2
  have hk : 0 < k := Real.sqrt_pos.2 (sub_pos.mpr hGap)
  have hkβ : 1/4-k^2 = β := by
    dsimp only [k]
    rw [Real.sq_sqrt (sub_nonneg.mpr hGap.le)]
    ring
  have hu' : ActualPDE.IsEigenSection Γ (1/4-k^2) u := hkβ.symm ▸ hu
  have hInv := lift_core_invariant Λ (literalWaistLift s)
  have hAxis : range (conjugateAxis (conjugator γ hγ)) ⊆ frontier C := by
    rw [←preimage_frontier Γ C hInv]
    intro x hx
    exact (hProj.trans hTrace) ▸ mem_image_of_mem _ hx
  have hArea : OrbitSurface.area Γ (imageDomain Γ C) = ENNReal.ofReal (2*Real.pi) :=
    actual_native_model_core_area D M N F hs s
  refine ⟨u,hu,c,γ,hγ,hnorm,hEig,hPos,hLen,hProj,hTrace,?_,?_,?_⟩
  · intro m r
    have h := actual_eigenfunction_mode_K13 Γ u k hu' γ hγ m r
    simpa only [hLen] using h
  · intro R hR
    have hMass : (∫ z, ‖u z‖^2 ∂OrbitSurface.area Γ) = 1 := by
      rw [←norm_toLp_sq_eq_integral _ _ hu.1.2,hnorm,one_pow]
    rcases eq_or_lt_of_le hR with rfl | hR'
    · change (∫ z in {z | (0:ℝ) ≤ infDist z Q}, ‖u z‖^2 ∂OrbitSurface.area Γ) ≤ Real.exp (-2*k*0)
      rw [show {z | (0:ℝ) ≤ infDist z Q} = univ by simp [infDist_nonneg],
        Measure.restrict_univ,hMass,mul_zero,Real.exp_zero]
    · have h := actual_funnel_halfLine_mass_decay_of_injective_cell Γ u k hk hu' γ hγ 0 R hR hInj
      dsimp only at h
      rw [zero_add,hMass,mul_one,←Measure.restrict_congr_set (actual_fermi_closed_tail_ae_eq Γ γ hγ R),
        exterior_fermi_closed_tail_eq_core_distance Γ C (CoreCover.coreDomain_closed _)
          (CoreCover.coreDomain_convex _) hInv o ho γ hγ hAxis hSide hCover R hR'] at h
      exact h
  · intro R l hl hR
    have hSup : GroundFunnelCutoffSupportBound Γ u s.val γ hγ := by
      intro T hT χ hχ
      have h := actual_funnel_cutoff_support_area Γ C (CoreCover.coreDomain_closed _) hInv γ hγ hAxis
        hCover hInj u T hT χ hχ
      simpa only [hArea,hLen] using h
    exact normalized_ground_funnel_metric_cut_of_eigenspace Γ C (CoreCover.coreDomain_closed _)
      (CoreCover.coreDomain_convex _) hInv o ho γ hγ hAxis hSide hCover hInj (F.graph s)
      u β k s.val hk (normalized_ground_funnel_cut_of_eigenspace Γ (F.graph s) u β hGap hu hEig hnorm γ hγ hInj)
      hSup R l hl hR

end WP.V5.Spectral.FunnelModes
