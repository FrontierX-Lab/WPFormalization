import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.LocalPhysicalRadialCutoffProduct
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.PinchingCuspExpression
import Papers.WP.Proof.Geometry.HyperbolicSubgroupLoops
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.PhysicalEndPartitionCutoff

/-! The same literal physical normal commutator applies to every original
width-one cusp on its measured positive area half-cell. -/

noncomputable section
set_option autoImplicit false

open Set Filter
open scoped MatrixGroups UpperHalfPlane Topology ContDiff

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving WP.V5.Stage1.FermiCollar

def originalCuspPhysicalPoint (P : SL(2,ℝ)) (a t : ℝ) : ℍ :=
  P • UpperHalfPlane.ofComplex ⟨t,a⁻¹⟩

private def originalCuspPhysicalLift (Γ : Subgroup SL(2,ℝ)) (u : ActualPDE.Surface Γ → ℂ)
    (P : SL(2,ℝ)) (a t : ℝ) : ℂ :=
  ActualPDE.zeroExtendedLift Γ u (moebiusComplex (Matrix.SpecialLinearGroup.mapGL ℝ P) ⟨t,a⁻¹⟩)

private theorem original_cusp_physical_lift_readout (Γ : Subgroup SL(2,ℝ))
    (u : ActualPDE.Surface Γ → ℂ) (P : SL(2,ℝ)) (a t : ℝ) (ha : 0 < a) :
    originalCuspPhysicalLift Γ u P a t = u (OrbitSurface.projection Γ (originalCuspPhysicalPoint P a t)) := by
  rw [originalCuspPhysicalLift]
  change ActualPDE.zeroExtendedLift Γ u ((originalCuspPhysicalPoint P a t : ℍ) : ℂ) = _
  exact actual_complex_lift_projection Γ u _

private theorem original_cusp_physical_lift_smooth (Γ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (u : ActualPDE.Surface Γ → ℂ)
    (hu : ActualPDE.IsSmoothSquareIntegrable Γ u) (P : SL(2,ℝ)) (a t : ℝ) (ha : 0 < a) :
    ContDiffAt ℝ 2 (fun x => originalCuspPhysicalLift Γ u P x t) a := by
  let g := Matrix.SpecialLinearGroup.mapGL ℝ P
  let w (x : ℝ) : ℂ := ⟨t,x⁻¹⟩
  have hw : ContDiffAt ℝ 2 w a := Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp a
    (contDiffAt_const.prodMk (contDiffAt_id.inv ha.ne'))
  have hi : 0 < (w a).im := inv_pos.mpr ha
  have hg : 0 < g.val.det := by simp [g]
  have hA : AnalyticAt ℂ (moebiusComplex g) (w a) := UpperHalfPlane.analyticAt_smul hg ⟨w a,hi⟩
  have hMap : ContDiffAt ℝ 2 (moebiusComplex g) (w a) := hA.contDiffAt.restrict_scalars ℝ
  have hM : 0 < (moebiusComplex g (w a)).im := (g • UpperHalfPlane.ofComplex (w a)).im_pos
  have hU : ContDiffAt ℝ 2 (ActualPDE.zeroExtendedLift Γ u) (moebiusComplex g (w a)) :=
    (hu.1.contDiffAt (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hM)).of_le (by simp)
  exact hU.comp a (hMap.comp a hw)

/-- The actual cusp operator has the same divergence expression as the
zero-waist model on the complete original positive area cell. -/
theorem actual_cusp_physical_divergence_form (Γ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (u : ActualPDE.Surface Γ → ℂ)
    (hu : ActualPDE.IsSmoothSquareIntegrable Γ u) (P : SL(2,ℝ)) (a t : ℝ) (ha : 0 < a) :
    ActualPDE.positiveHyperbolicExpression Γ u (originalCuspPhysicalPoint P a t) =
      physicalPinchingLaplacian 0 (fun p => originalCuspPhysicalLift Γ u P p.1 p.2) a t := by
  have h := actual_pinching_cusp_expression Γ u hu P a⁻¹ t (inv_pos.mpr ha)
  simp only [inv_inv] at h
  have hU := original_cusp_physical_lift_smooth Γ u hu P a t ha
  rw [physicalPinchingLaplacian,pinching_radial_divergence_form 0 a _ hU]
  simpa only [originalCuspPhysicalPoint,originalCuspPhysicalLift,zero_pow (by norm_num : (2:ℕ) ≠ 0),zero_add,Function.comp_apply,
    show UpperHalfPlane.ofComplex (⟨t,a⁻¹⟩ : ℂ) = (⟨⟨t,a⁻¹⟩,inv_pos.mpr ha⟩ : ℍ) from
      UpperHalfPlane.ofComplex_apply_of_im_pos (inv_pos.mpr ha)] using h

/-- The exact model commutator of two original smooth quotient test
functions uses the same physical `a² κ'` as the closing cusp row. -/
theorem actual_cusp_physical_graph_commutator
    (H G : Subgroup SL(2,ℝ)) (hHG : H ≤ G)
    [DiscreteTopology H] [IsCancelSMul H ℍ] [DiscreteTopology G] [IsCancelSMul G ℍ]
    (u : ActualPDE.Surface G → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable G u)
    (χ : ActualPDE.Surface H → ℂ) (κ : ℝ → ℝ) (hκ : ContDiff ℝ 2 κ)
    (hv : ActualPDE.IsSmoothSquareIntegrable H (fun x => χ x*u (SubgroupLoops.inclusion H G hHG x)))
    (P : SL(2,ℝ)) (hRead : ∀ (a t : ℝ), 0 < a →
      χ (OrbitSurface.projection H (originalCuspPhysicalPoint P a t)) = (κ a : ℂ))
    (a t : ℝ) (ha : 0 < a) :
    let X := originalCuspPhysicalPoint P a t
    let U (x y : ℝ) := originalCuspPhysicalLift G u P x y
    ActualPDE.positiveHyperbolicExpression H (fun x => χ x*u (SubgroupLoops.inclusion H G hHG x)) X -
      χ (OrbitSurface.projection H X)*ActualPDE.positiveHyperbolicExpression G u X =
      -physicalRadialCutoffDifferential (fun x => (0^2+x^2)*deriv κ x) (fun x => U x t) a := by
  intro X U
  let v (x : ActualPDE.Surface H) := χ x*u (SubgroupLoops.inclusion H G hHG x)
  let V (x y : ℝ) := originalCuspPhysicalLift H v P x y
  have hCut (x y : ℝ) (hx : 0 < x) : V x y = (κ x : ℂ)*U x y := by
    rw [show V x y = originalCuspPhysicalLift H v P x y from rfl,
      original_cusp_physical_lift_readout H v P x y hx]
    change χ (OrbitSurface.projection H (originalCuspPhysicalPoint P x y)) *
      u (SubgroupLoops.inclusion H G hHG (OrbitSurface.projection H (originalCuspPhysicalPoint P x y))) = _
    rw [SubgroupLoops.inclusion_projection,hRead x y hx]
    congr 1
    exact (original_cusp_physical_lift_readout G u P x y hx).symm
  have hr : (fun x => V x t) =ᶠ[𝓝 a] fun x => (κ x : ℂ)*U x t := by
    filter_upwards [Ioi_mem_nhds ha] with x hx
    exact hCut x t hx
  have hD := hr.deriv
  have hD' : (fun x => ((0^2+x^2 : ℝ) : ℂ)*deriv (fun y => V y t) x) =ᶠ[𝓝 a]
      (fun x => ((0^2+x^2 : ℝ) : ℂ)*deriv (fun y => (κ y : ℂ)*U y t) x) :=
    hD.mono (fun x hx => congrArg (fun z : ℂ => ((0^2+x^2 : ℝ) : ℂ)*z) hx)
  have hA : (fun y => V a y) = fun y => (κ a : ℂ)*U a y := funext (fun y => hCut a y ha)
  have hLap : physicalPinchingLaplacian 0 (fun p => V p.1 p.2) a t =
      physicalPinchingLaplacian 0 (fun p => (κ p.1 : ℂ)*U p.1 p.2) a t := by
    simp only [physicalPinchingLaplacian,hD'.deriv_eq,hA]
  change ActualPDE.positiveHyperbolicExpression H v X -
    χ (OrbitSurface.projection H X)*ActualPDE.positiveHyperbolicExpression G u X = _
  rw [actual_cusp_physical_divergence_form H v hv P a t ha,
    actual_cusp_physical_divergence_form G u hu P a t ha,hRead a t ha,hLap]
  exact physical_pinching_laplacian_cutoff_at 0 a t κ (fun p => U p.1 p.2) hκ.contDiffAt
    (original_cusp_physical_lift_smooth G u hu P a t ha)

set_option maxHeartbeats 1200000 in
-- Compact radial testing permits a smooth representative through the inactive area.
/-- On the complete original cusp the exact graph commutator can be
tested by a globally smooth area-plane profile agreeing on the actual
compact transition. -/
theorem actual_cusp_graph_commutator_on_positive_area
    (H G : Subgroup SL(2, ℝ)) (hHG : H ≤ G)
    [DiscreteTopology H] [IsCancelSMul H ℍ] [DiscreteTopology G] [IsCancelSMul G ℍ]
    (u : ActualPDE.Surface G → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable G u)
    (χ : ActualPDE.Surface H → ℂ) (κ : ℝ → ℝ) (hκ : ContDiff ℝ 2 κ)
    (hv : ActualPDE.IsSmoothSquareIntegrable H (fun x => χ x * u (SubgroupLoops.inclusion H G hHG x)))
    (P : SL(2, ℝ)) (hRead : ∀ (a t : ℝ), 0 < a →
      χ (OrbitSurface.projection H (originalCuspPhysicalPoint P a t)) = (κ a : ℂ))
    (A A₁ : ℝ) (hA : 0 < A) (hBand : tsupport (deriv κ) ⊆ Icc A A₁) :
    ∃ f : ℝ × ℝ → ℂ, ContDiff ℝ 1 f ∧
      (∀ a ∈ Icc A A₁, ∀ t, f (a,t) =
        u (OrbitSurface.projection G (originalCuspPhysicalPoint P a t))) ∧
      ∀ a t, 0 < a →
        let X := originalCuspPhysicalPoint P a t
        ActualPDE.positiveHyperbolicExpression H
          (fun x => χ x * u (SubgroupLoops.inclusion H G hHG x)) X -
          χ (OrbitSurface.projection H X) * ActualPDE.positiveHyperbolicExpression G u X =
        -physicalRadialCutoffDifferential (fun x => (0^2+x^2)*deriv κ x) (fun x => f (x,t)) a := by
  let U (p : ℝ × ℝ) := originalCuspPhysicalLift G u P p.1 p.2
  let η := physicalEndExteriorCutoff (A / 3) (A / 2)
  let f (p : ℝ × ℝ) := (η p.1 : ℂ) * U p
  have hLevels : A/3 < A/2 := by linarith
  have hSmooth : ContDiff ℝ 1 f := by
    apply contDiff_iff_contDiffAt.mpr
    intro p
    by_cases hp : 0 < p.1
    · let g := Matrix.SpecialLinearGroup.mapGL ℝ P
      let w (x : ℝ × ℝ) : ℂ := ⟨x.2,x.1⁻¹⟩
      have hW : ContDiffAt ℝ 1 w p := Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp p
        (contDiffAt_snd.prodMk (contDiffAt_fst.inv hp.ne'))
      have hG : 0 < g.val.det := by simp [g]
      have hZ : 0 < (w p).im := inv_pos.mpr hp
      have hM : ContDiffAt ℝ 1 (moebiusComplex g) (w p) :=
        (UpperHalfPlane.analyticAt_smul hG ⟨w p,hZ⟩).contDiffAt.restrict_scalars ℝ
      have hPos : 0 < (moebiusComplex g (w p)).im :=
        (g • UpperHalfPlane.ofComplex (w p)).im_pos
      have hU : ContDiffAt ℝ 1 U p :=
        ((hu.1.contDiffAt (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hPos)).of_le
          (by simp)).comp p (hM.comp p hW)
      have hηC : ContDiff ℝ 1 η := (physical_end_cutoffs_contDiff _ _).1.of_le (by simp)
      have hη : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => (η q.1 : ℂ)) p :=
        Complex.ofRealCLM.contDiff.contDiffAt.comp p (hηC.contDiffAt.comp p contDiffAt_fst)
      exact hη.mul hU
    · have hN : p.1 < A/3 := (le_of_not_gt hp).trans_lt (by linarith)
      have hEq : f =ᶠ[𝓝 p] fun _ => (0 : ℂ) := by
        filter_upwards [continuous_fst.continuousAt (Iio_mem_nhds hN)] with q hq
        change q.1 < A/3 at hq
        simp only [f,show η q.1 = 0 from (physical_end_cutoffs_left hLevels hq.le).1,
          Complex.ofReal_zero,zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hEq
  refine ⟨f,hSmooth,?_,?_⟩
  · intro a ha t
    have ha' : 0 < a := hA.trans_le ha.1
    have hOne : η a = 1 := (physical_end_cutoffs_right hLevels (by linarith only [hA,ha.1])).1
    simpa only [f,U,hOne,Complex.ofReal_one,one_mul] using
      original_cusp_physical_lift_readout G u P a t ha'
  intro a t ha
  dsimp only
  rw [actual_cusp_physical_graph_commutator H G hHG u hu χ κ hκ hv P hRead a t ha]
  apply congrArg Neg.neg
  by_cases hp : A/2 < a
  · have hEq : (fun x => f (x,t)) =ᶠ[𝓝 a] fun x => U (x,t) := by
      filter_upwards [Ioi_mem_nhds hp] with x hx
      have hOne : η x = 1 := (physical_end_cutoffs_right hLevels hx.le).1
      simp only [f,hOne,Complex.ofReal_one,one_mul]
    have hVal := Filter.EventuallyEq.eq_of_nhds hEq
    change f (a,t) = U (a,t) at hVal
    simp only [physicalRadialCutoffDifferential,hEq.deriv_eq,hVal,U]
  · have hN : a < A := (le_of_not_gt hp).trans_lt (by linarith)
    have hEq : (fun x => (0^2+x^2)*deriv κ x) =ᶠ[𝓝 a] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hN] with x hx
      have hOut : x ∉ tsupport (deriv κ) := fun q => hx.not_ge (hBand q).1
      rw [image_eq_zero_of_notMem_tsupport hOut,mul_zero]
    have hZ : (0^2+a^2)*deriv κ a = 0 := Filter.EventuallyEq.eq_of_nhds hEq
    simp only [physicalRadialCutoffDifferential,hEq.deriv_eq,deriv_const,hZ,Complex.ofReal_zero,
      mul_zero,zero_mul,add_zero]

end WP.V5.Spectral.SchulzeExact
