import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualFiniteCompactFourierData

/-! A literal common retained compact set and the moving actual squared
partition produce the local actual compact Green trace. -/

noncomputable section
set_option autoImplicit false

open Set Filter Metric MeasureTheory InnerProductSpace
open scoped ContDiff MatrixGroups UpperHalfPlane NNReal Topology

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.Geometry.HyperbolicModel
open WP.V5.Spectral.ModelZeta

local instance (s : ℝ≥0) : DiscreteTopology (sourceGroup s) :=
  literalNormalSourceFamily.discrete s
local instance (s : ℝ≥0) : IsCancelSMul (sourceGroup s) ℍ :=
  literalNormalSourceFamily.free s

set_option maxHeartbeats 800000 in
/-- The exact finite Fourier trace and its physical compact area are
obtained on a genuine closed waist neighborhood of every local center. -/
theorem exists_actual_moving_compact_core_trace
    (s₀ : ℝ≥0) (S : Set ℝ≥0) (hS : S ∈ 𝓝 s₀) (K : Set ℍ) (hK : IsCompact K)
    (w : ℝ) (hw : 1 < w) (hwRef : (w : ℂ) * (1 - (w : ℂ)) = -1)
    (θ : ∀ s : ℝ≥0, OrbitSurface (sourceGroup s) → ℝ)
    (hθ : ∀ s ∈ S, Continuous (θ s))
    (hLift : ∀ s ∈ S, ∀ q, θ s q ≠ 0 → q ∈ OrbitSurface.projection (sourceGroup s) '' K)
    (hJoint : ∀ L : Set ℍ, IsCompact L →
      ContinuousOn (fun p : ℝ≥0 × ℍ => (θ p.1 (OrbitSurface.projection (sourceGroup p.1) p.2))^2)
        (S ×ˢ L))
    (u : ∀ s : ℝ≥0, normalSourceHilbert literalNormalSourceFamily s)
    (hu : ∀ s ∈ S, normalSourcePoleProjection literalNormalSourceFamily s = rankOne ℂ (u s) (u s)) :
    ∃ T : Set ℝ≥0, T ∈ 𝓝 s₀ ∧ IsCompact T ∧ T ⊆ S ∧
      Continuous (fun s : T => ∫ x in OrbitSurface.fundamentalDomain (sourceGroup s),
        (θ s (OrbitSurface.projection (sourceGroup s) x)) ^ 2) ∧
      ∃ C : T → ℂ → ℂ,
        (∀ s, AnalyticOnNhd ℂ (C s) (rightHalfPlane (1 / 2))) ∧
        Continuous (fun p : T × RightSpectralParameter => C p.1 p.2.val) ∧
        ∀ (s : T) (r : ℝ), 1 < r →
          let Γ := sourceGroup s
          let D := OrbitSurface.fundamentalDomain Γ
          let π := OrbitSurface.projection Γ
          let d := freeGreenAbelHolomorphicDiagonal (w : ℂ) (r : ℂ)
          let K := orbitRegularizedGreenDifferenceKernel Γ (originalInitialGreenDifferenceProfile r w d)
          let J (x : ℍ) := ((θ s (π x) ^ 2 : ℝ) : ℂ) * K (π x) (π x)
          let m := ∫ x in D, θ s (π x) ^ 2 * ‖u s (π x)‖ ^ 2
          let pole (v : ℝ) := ((modelEnergy s.val.val : ℂ) - (v : ℂ) * (1 - (v : ℂ)))⁻¹
          IntegrableOn J D ∧
            (∫ x in D, J x) = C s (r : ℂ) + (m : ℂ) * (pole r - pole w) := by
  classical
  obtain ⟨J,c,δ,_,η,hPos,hChart,hInj⟩ := exists_uniform_finite_physical_bump_cover s₀ K hK
  let W : Set ℝ≥0 := {s | ∀ i ∈ J, InjOn (OrbitSurface.projection (sourceGroup s))
    (UpperHalfPlane.coe ⁻¹' physicalHalfOpenSquare (c i) (δ i))}
  have hW : W ∈ 𝓝 s₀ := hInj
  obtain ⟨d,hd,hBall⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hS hW)
  let T := closedBall s₀ (d/2)
  have hT : IsCompact T := isCompact_closedBall _ _
  have hSub : T ⊆ S ∩ W := (closedBall_subset_ball (by linarith)).trans hBall
  have hTS : T ⊆ S := hSub.trans inter_subset_left
  have hN : T ∈ 𝓝 s₀ := closedBall_mem_nhds _ (half_pos hd)
  have hClosed (i : ℍ) (hi : i ∈ J) :
      affinePhysicalSquare (c i) (δ i) '' (Icc 0 1 ×ˢ Icc 0 1) ⊆ ActualPDE.upperHalfPlaneSet :=
    fun z hz => ((hChart i hi).2.2.2.2.2.2 z hz).1
  have hJointT (L : Set ℍ) (hL : IsCompact L) :
      ContinuousOn (fun p : T × ℍ => (θ p.1 (OrbitSurface.projection (sourceGroup p.1) p.2))^2)
        (univ ×ˢ L) :=
    (hJoint L hL).comp ((continuous_subtype_val.comp continuous_fst).prodMk
      continuous_snd).continuousOn (fun p hp => ⟨hTS p.1.property,hp.2⟩)
  obtain ⟨a,G,ha,hG,hOff,hEval,hPart⟩ := exists_actual_finite_compact_fourier_data T J K hK c δ η
    (fun i hi => (hChart i hi).1) hClosed (fun i hi => (hChart i hi).2.2.1)
    (fun i hi => (hChart i hi).2.2.2.1) (fun i hi => (hChart i hi).2.2.2.2.1)
    (fun i hi s => (hSub s.property).2 i hi) hPos (fun s => θ s)
    (fun s => hθ s (hTS s.property)) (fun s => hLift s (hTS s.property)) hJointT
  let V (i : J) := affinePhysicalSquare (c i) (δ i) '' (Ioo 0 1 ×ˢ Ioo 0 1)
  have hηV (i : J) : tsupport (η i) ⊆ V i := (hChart i i.property).2.2.2.2.1
  refine ⟨T,hN,hT,hTS,?_⟩
  apply exists_actual_fourth_power_core_trace T hT w hw hwRef (fun s => θ s)
    (fun i : J => c i) (fun i : J => δ i) (fun i => (hChart i i.property).1)
    (fun i => hClosed i i.property) (fun i s => (hSub s.property).2 i i.property)
    (fun i : J => η i) (fun i => (hChart i i.property).2.2.1)
    (fun i => (hChart i i.property).2.2.2.1) hηV V
    (fun i => isOpen_actual_open_physical_square (c i) (δ i) (hChart i i.property).1)
    (fun i => (image_mono (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)).trans
      (hClosed i i.property)) hηV (fun i => a i) (fun i => ha i i.property)
    (fun i => G i) (fun i s => (hG i i.property s).1) (fun i s => (hG i i.property s).2)
    (fun i => hOff i i.property) (fun i => hEval i i.property) ?_ (fun s => u s)
    (fun s => hu s (hTS s.property))
  intro s q
  rw [Finset.univ_eq_attach,Finset.sum_attach J (fun i => G i s q)]
  exact hPart s q

end WP.V5.Spectral.SchulzeExact
