import Papers.WP.Proof.Local.BrownianDiscPotential
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.NativeSmoothExhaustion
import Batteries.Tactic.OpenPrivate

/-! Compact tests and localization for the native Brownian generator. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory InnerProductSpace
open scoped UpperHalfPlane MatrixGroups NNReal ENNReal Topology ContDiff Manifold

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

local notation "Q" => OrbitSurface Γ

open WP.V5.Spectral.FilledCurvature (euclideanLaplacian_eq)
open private compact_smooth_cutoff native_continuous_of_smooth_lift from
  Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.NativeSmoothExhaustion

/-- A nonnegative test equal to one near a prescribed compact set. -/
theorem brownian_compact_test (K : Set Q) (hK : IsCompact K) :
    ∃ v : Q → ℝ, Continuous v ∧ HasCompactSupport v ∧
      (∀ z : ℍ, ContDiffAt ℝ 2 (realComplexLift Γ v) (z : ℂ)) ∧
      (∀ q, v q ∈ Icc (0 : ℝ) 1) ∧ ∀ q ∈ K, ∀ᶠ p in 𝓝 q, v p = 1 := by
  obtain ⟨u, hu, hs, hi⟩ := compact_smooth_cutoff Γ K hK
  have hcu := native_continuous_of_smooth_lift Γ u hu
  let f := fun x : ℝ => Real.smoothTransition (2 * x)
  have hf : ContDiff ℝ 2 f :=
    (Real.smoothTransition.contDiff (n := 2)).comp (contDiff_const.mul contDiff_id)
  have hz : f 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
  refine ⟨f ∘ u, hf.continuous.comp hcu, hs.comp_left hz, ?_, fun _ =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, ?_⟩
  · intro z
    have he : realComplexLift Γ (f ∘ u) =ᶠ[𝓝 (z : ℂ)] f ∘ realComplexLift Γ u := by
      rw [Filter.EventuallyEq, ← UpperHalfPlane.isOpenEmbedding_coe.map_nhds_eq z, eventually_map]
      exact Eventually.of_forall fun w => by
        simp only [realComplexLift_projection, Function.comp_apply]
    exact (hf.contDiffAt.comp _ ((hu z).of_le (by simp))).congr_of_eventuallyEq he
  · intro q hq
    have hn : ∀ᶠ p in 𝓝 q, (1 : ℝ) / 2 < u p :=
      hcu.continuousAt.eventually (lt_mem_nhds (by linarith [hi q hq]))
    filter_upwards [hn] with p hp
    exact Real.smoothTransition.one_of_one_le (by linarith)

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem brownian_lift_germ (f g : Q → ℝ) (z : ℍ)
    (h : f =ᶠ[𝓝 (OrbitSurface.projection Γ z)] g) :
    realComplexLift Γ f =ᶠ[𝓝 (z : ℂ)] realComplexLift Γ g := by
  rw [Filter.EventuallyEq, ← UpperHalfPlane.isOpenEmbedding_coe.map_nhds_eq z, eventually_map]
  filter_upwards [(OrbitSurface.continuous_projection Γ).continuousAt.eventually h] with w hw
  simpa only [realComplexLift_projection] using hw

omit [IsCancelSMul Γ ℍ] in
theorem brownian_generator_support (v : Q → ℝ)
    (hv : ∀ z : ℍ, ContDiffAt ℝ 2 (realComplexLift Γ v) (z : ℂ))
    (hs : HasCompactSupport v) : HasCompactSupport (nativeBrownianGenerator Γ v hv) := by
  refine HasCompactSupport.of_support_subset_isCompact hs.isCompact ?_
  intro q hq
  by_contra hn
  let z := OrbitSurface.representative Γ q
  have hz : OrbitSurface.projection Γ z = q := OrbitSurface.representative_rightInverse Γ q
  have he : realComplexLift Γ v =ᶠ[𝓝 (z : ℂ)] fun _ => 0 := by
    rw [Filter.EventuallyEq, ← UpperHalfPlane.isOpenEmbedding_coe.map_nhds_eq z, eventually_map]
    have hh : v =ᶠ[𝓝 (OrbitSurface.projection Γ z)] 0 :=
      hz.symm ▸ notMem_tsupport_iff_eventuallyEq.mp hn
    filter_upwards [(OrbitSurface.continuous_projection Γ).continuousAt.eventually hh] with w hw
    simpa only [realComplexLift_projection, Pi.zero_apply] using hw
  apply hq
  rw [← hz, nativeBrownianGenerator_projection, upstairsBrownianGenerator,
    brownian_laplacian_germ _ _ _ he, euclideanLaplacian_eq _ _ contDiffAt_const,
    laplacian_const, Pi.zero_apply, mul_zero]

theorem brownian_localization (F : Q → ℝ) (hF : Continuous F) (h0 : ∀ q, 0 ≤ F q)
    (hf : ∀ z : ℍ, ContDiffAt ℝ 2 (realComplexLift Γ F) (z : ℂ))
    (K : Set Q) (hK : IsCompact K) :
    ∃ f : Q → ℝ, Continuous f ∧ HasCompactSupport f ∧ (∀ q, 0 ≤ f q) ∧
      ∃ hd : ∀ z : ℍ, ContDiffAt ℝ 2 (realComplexLift Γ f) (z : ℂ),
        ∀ q ∈ K, f q = F q ∧ nativeBrownianGenerator Γ f hd q =
          nativeBrownianGenerator Γ F hf q := by
  obtain ⟨u, hu, hs, hd, hi, hk⟩ := brownian_compact_test Γ K hK
  have hg (z : ℍ) : ContDiffAt ℝ 2 (realComplexLift Γ (u * F)) (z : ℂ) := by
    apply ((hd z).mul (hf z)).congr_of_eventuallyEq
    rw [Filter.EventuallyEq, ← UpperHalfPlane.isOpenEmbedding_coe.map_nhds_eq z, eventually_map]
    exact Eventually.of_forall fun w => by simp only [realComplexLift_projection, Pi.mul_apply]
  refine ⟨u * F, hu.mul hF, hs.mul_right, fun q => mul_nonneg (hi q).1 (h0 q), hg, ?_⟩
  intro q hq
  have he : u * F =ᶠ[𝓝 q] F := by
    filter_upwards [hk q hq] with p hp
    rw [Pi.mul_apply, hp, one_mul]
  refine ⟨he.self_of_nhds, ?_⟩
  let z := OrbitSurface.representative Γ q
  have hz : OrbitSurface.projection Γ z = q := OrbitSurface.representative_rightInverse Γ q
  rw [← hz] at he ⊢
  rw [nativeBrownianGenerator_projection, nativeBrownianGenerator_projection,
    upstairsBrownianGenerator, upstairsBrownianGenerator,
    brownian_laplacian_germ _ _ _ (brownian_lift_germ Γ _ _ _ he)]

/-- The bounded positive superharmonic function has enough negative drift
to dominate any single compactly supported continuous observable. -/
theorem brownian_disc_drift
    (hDisk : Nonempty (WP.V5.Local.ConformalWitness.CuspDiskFamily.FilledPoint Γ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯
      WP.V5.Local.unitDisc)) (g : Q → ℝ) (hg : Continuous g) (hs : HasCompactSupport g) :
    ∃ (F : Q → ℝ) (c : ℝ), Continuous F ∧ (∀ q, F q ∈ Icc (0 : ℝ) 1) ∧ 0 < c ∧
      ∃ hf : ∀ z : ℍ, ContDiffAt ℝ 2 (realComplexLift Γ F) (z : ℂ),
        ∀ q, nativeBrownianGenerator Γ F hf q ≤ -(c * g q) := by
  obtain ⟨h, hh, hi, hd, hl⟩ := brownian_disc_potential Γ hDisk
  let F := fun q => 1 - h q
  let L := nativeBrownianGenerator Γ h hd
  have hL : Continuous L := nativeBrownianGenerator_continuous Γ h hd
  have hcg : HasCompactSupport (g / L) := hs.mono (by
    intro x hx
    contrapose! hx
    simp only [Function.mem_support, ne_eq, not_not] at *
    rw [Pi.div_apply, hx, zero_div])
  obtain ⟨C, hC⟩ := hcg.exists_bound_of_continuous (hg.div hL (fun q => (hl q).ne'))
  let A := |C| + 1
  have ha : 0 < A := by unfold A; positivity
  have he (z : ℍ) : realComplexLift Γ F =ᶠ[𝓝 (z : ℂ)]
      (fun _ => (1 : ℝ)) - realComplexLift Γ h := by
    rw [Filter.EventuallyEq, ← UpperHalfPlane.isOpenEmbedding_coe.map_nhds_eq z, eventually_map]
    exact Eventually.of_forall fun w => by
      simp only [realComplexLift_projection, Pi.sub_apply, F]
  have h1 (z : ℍ) : ContDiffAt ℝ 2 (fun _ : ℂ => (1 : ℝ)) (z : ℂ) := contDiffAt_const
  have hf (z : ℍ) : ContDiffAt ℝ 2 (realComplexLift Γ F) (z : ℂ) :=
    ((h1 z).sub (hd z)).congr_of_eventuallyEq (he z)
  refine ⟨F, A⁻¹, continuous_const.sub hh, fun q =>
    ⟨sub_nonneg.mpr (hi q).2, sub_le_self _ (hi q).1⟩, inv_pos.mpr ha, hf, ?_⟩
  intro q
  have hdq : nativeBrownianGenerator Γ F hf q = -L q := by
    let z := OrbitSurface.representative Γ q
    have hz : OrbitSurface.projection Γ z = q := OrbitSurface.representative_rightInverse Γ q
    unfold L
    rw [← hz, nativeBrownianGenerator_projection, nativeBrownianGenerator_projection,
      upstairsBrownianGenerator, upstairsBrownianGenerator, brownian_laplacian_germ _ _ _ (he z),
      euclideanLaplacian_eq ((fun _ => (1 : ℝ)) - realComplexLift Γ h) _ ((h1 z).sub (hd z)),
      euclideanLaplacian_eq _ _ (hd z),
      (h1 z).laplacian_sub (hd z), laplacian_const, Pi.zero_apply, zero_sub, mul_neg]
  rw [hdq, neg_le_neg_iff, inv_mul_le_iff₀ ha, ← div_le_iff₀ (show 0 < L q from hl q)]
  exact (le_abs_self _).trans ((hC q).trans ((le_abs_self C).trans (le_add_of_nonneg_right
    (by norm_num : (0 : ℝ) ≤ 1))))

end WP.V5.Local.ConformalWitness.AnchoredHull
