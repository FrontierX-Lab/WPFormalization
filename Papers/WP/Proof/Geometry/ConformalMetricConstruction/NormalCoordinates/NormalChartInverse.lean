import Papers.WP.Proof.Geometry.ConformalMetricConstruction.NormalCoordinates.NormalExponentialComparison
import Papers.WP.Proof.Geometry.ConformalMetricConstruction.ChartDistance

/-! The inverse of the actual normal diffeomorphism and its derivative along
the original globally C¹ curves. -/

noncomputable section
set_option autoImplicit false
open Filter Function IsManifold Set
open scoped ContDiff Manifold Topology

namespace WP.V5.Geometry.ConformalNormal.MetricConstruction

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  {A : CountableAtlas M} (w : AtlasWeight M A)

/-- The literal original normal diffeomorphism gives a single smooth inverse
on its true open image. -/
theorem exists_original_normal_inverse {p : M} {r : ℝ} (h : IsNormalRadius w p r) :
    ∃ W : TopologicalSpace.Opens M, ∃ B : M → ℂ,
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ B W ∧
      MapsTo (exponential w p) (tangentBall w p r) W ∧
      MapsTo B W (tangentBall w p r) ∧
      LeftInvOn B (exponential w p) (tangentBall w p r) ∧ RightInvOn B (exponential w p) W := by
  classical
  obtain ⟨_, W, e, he⟩ := h
  let B (q : M) := if hq : q ∈ W then ((e.symm ⟨q, hq⟩ : tangentBall w p r) : ℂ) else 0
  have hEq (q : W) : B q = ((e.symm q : tangentBall w p r) : ℂ) := dite_eq_left q.2
  have heSmooth : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun q : W ↦ B q) := by
    rw [show (fun q : W ↦ B q) = (Subtype.val : tangentBall w p r → ℂ) ∘ e.symm
      from funext hEq]
    exact contMDiff_subtype_val.comp e.symm.contMDiff
  refine ⟨W, B, (fun q hq ↦ ?_), (fun v hv ↦ ?_), (fun q hq ↦ ?_),
    (fun v hv ↦ ?_), (fun q hq ↦ ?_)⟩
  · exact ((contMDiffAt_subtype_iff (U := W) (x := ⟨q, hq⟩)).mp
      heSmooth.contMDiffAt).contMDiffWithinAt
  · rw [← he ⟨v, hv⟩]
    exact (e ⟨v, hv⟩).2
  · rw [show B q = _ from hEq ⟨q, hq⟩]
    exact (e.symm ⟨q, hq⟩).2
  · rw [← he ⟨v, hv⟩]
    rw [hEq (e ⟨v, hv⟩), e.symm_apply_apply]
  · rw [show B q = _ from hEq ⟨q, hq⟩, ← he (e.symm ⟨q, hq⟩), e.apply_symm_apply]

variable [IsManifold 𝓘(ℂ, ℂ) ω M]

/-- The globally C¹ curves used in the original intrinsic distance are
manifold C¹ for the underlying real atlas. -/
theorem contMDiff_original_curve {γ : ℝ → M} (hγ : IsC1Curve A γ) :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ := by
  let _ : IsManifold 𝓘(ℝ, ℂ) ∞ M :=
    WP.V5.Spectral.NormalWeakH1.isManifold_real_of_complex_analytic
  intro t
  let i := chartIndex A (γ t)
  let e := A.chart i
  have hSource : γ t ∈ e.source := chartIndex_mem A _
  have hOpen := (e.open_source.preimage hγ.1).mem_nhds hSource
  have hE : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 e.symm (e (γ t)) := by
    have hMax : e ∈ maximalAtlas 𝓘(ℝ, ℂ) ∞ M :=
      IsManifold.subset_maximalAtlas (A.mem_atlas i)
    exact ((contMDiffOn_symm_of_mem_maximalAtlas hMax).contMDiffAt
      (e.open_target.mem_nhds (e.map_source hSource))).of_le (by simp)
  have hZ : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (e ∘ γ) t :=
    ((hγ.2 i).contDiffAt hOpen).contMDiffAt
  refine (hE.comp t hZ).congr_of_eventuallyEq ?_
  filter_upwards [hOpen] with a ha
  exact (e.left_inv ha).symm

/-- Along an original curve, the velocity in any fixed original chart is
the differential of the original exponential applied to the velocity in its
true inverse chart. -/
theorem original_curve_velocity_eq_exp_fderiv
    {p : M} {r : ℝ} (h : IsNormalRadius w p r)
    {W : TopologicalSpace.Opens M} {B : M → ℂ}
    (hB : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ B W)
    (hBU : MapsTo B W (tangentBall w p r)) (hinv : RightInvOn B (exponential w p) W)
    {γ : ℝ → M} (hγ : IsC1Curve A γ)
    (i : ℕ) {t : ℝ} (ht : γ t ∈ W) (hi : γ t ∈ (A.chart i).source) :
    let F := (A.chart i) ∘ exponential w p
    ContDiffAt ℝ 1 (B ∘ γ) t ∧
    fderiv ℝ ((A.chart i) ∘ γ) t 1 =
      fderiv ℝ F (B (γ t)) (fderiv ℝ (B ∘ γ) t 1) := by
  intro F
  have hD : ContDiffAt ℝ 1 (B ∘ γ) t :=
    (((hB (γ t) ht).contMDiffAt (W.isOpen.mem_nhds ht)).of_le (by simp)).comp
      t (contMDiff_original_curve hγ t) |>.contDiffAt
  have hEnd : exponential w p (B (γ t)) ∈ (A.chart i).source := by
    rw [hinv ht]
    exact hi
  have hExp : DifferentiableAt ℝ F (B (γ t)) :=
    (contDiffAt_original_exponential_chart w h i (hBU ht) hEnd).differentiableAt (by simp)
  have heq : (A.chart i) ∘ γ =ᶠ[𝓝 t] F ∘ (B ∘ γ) := by
    filter_upwards [(W.isOpen.preimage hγ.1).mem_nhds ht] with a ha
    change (A.chart i) (γ a) = (A.chart i) (exponential w p (B (γ a)))
    rw [hinv ha]
  refine ⟨hD, ?_⟩
  rw [heq.fderiv_eq, fderiv_comp t hExp (hD.differentiableAt (by simp)),
    ContinuousLinearMap.comp_apply, Function.comp_apply]

end WP.V5.Geometry.ConformalNormal.MetricConstruction
