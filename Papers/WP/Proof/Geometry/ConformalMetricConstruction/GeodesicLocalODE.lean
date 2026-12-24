import Papers.WP.Proof.Geometry.ConformalMetricConstruction.GeodesicEnergy
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.RCLike

noncomputable section
set_option autoImplicit false
open Filter InnerProductSpace Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace WP.V5.Geometry.ConformalNormal.MetricConstruction

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  {A : CountableAtlas M} (w : AtlasWeight M A)

/-- First-order form of the original two-coordinate conformal geodesic ODE. -/
def chartGeodesicSpray (i : ℕ) (q : ℂ × ℂ) : ℂ × ℂ :=
  (q.2, geodesicAcceleration w i q.1 q.2)

/-- This is smooth over the literal original chart target, with no change
of conformal factor or chart acceleration. -/
theorem contDiffOn_chartGeodesicSpray (hw : SmoothWeight M w) (i : ℕ) :
    ContDiffOn ℝ ∞ (chartGeodesicSpray w i) ((A.chart i).target ×ˢ univ) := by
  let U := (A.chart i).target
  let D := U ×ˢ (univ : Set ℂ)
  let L := halfLogWeight w i
  have hL : ContDiffOn ℝ ∞ L U := (hw i |>.log (fun q hq => (w.positive i q hq).ne')).div_const 2
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ L) U := hL.fderiv_of_isOpen (A.chart i).open_target (by simp)
  have hFirst : MapsTo Prod.fst D U := fun _ hq => hq.1
  have hPrime : ContDiffOn ℝ ∞ (fun q : ℂ × ℂ => fderiv ℝ L q.1) D :=
    hD.comp contDiff_fst.contDiffOn hFirst
  have hAt (v : ℂ) : ContDiffOn ℝ ∞ (fun q : ℂ × ℂ => fderiv ℝ L q.1 v) D :=
    hPrime.clm_apply contDiffOn_const
  have hGrad : ContDiffOn ℝ ∞ (fun q : ℂ × ℂ => localGradient L q.1) D :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (hAt 1)).add
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn (hAt Complex.I)).mul contDiffOn_const)
  have hApply : ContDiffOn ℝ ∞ (fun q : ℂ × ℂ => fderiv ℝ L q.1 q.2) D :=
    hPrime.clm_apply contDiff_snd.contDiffOn
  have hSnd : ContDiffOn ℝ ∞ (Prod.snd : ℂ × ℂ → ℂ) D := contDiff_snd.contDiffOn
  have hNorm : ContDiffOn ℝ ∞ (fun q : ℂ × ℂ => ‖q.2‖ ^ 2) D := hSnd.norm_sq ℂ
  exact hSnd.prodMk ((hNorm.smul hGrad).sub
    ((contDiffOn_const.mul hApply).smul hSnd))

private theorem contDiffAt_chartGeodesicSpray (hw : SmoothWeight M w) (i : ℕ)
    {q : ℂ × ℂ} (hq : q.1 ∈ (A.chart i).target) : ContDiffAt ℝ 1 (chartGeodesicSpray w i) q := by
  apply ((contDiffOn_chartGeodesicSpray w hw i).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffAt
  exact ((A.chart i).open_target.prod isOpen_univ).mem_nhds ⟨hq, mem_univ _⟩

/-- Existential local solution of the exact original conformal chart ODE.
Both components, the chart point and its genuine derivative, stay tied to
the same local trajectory with the prescribed initial state. -/
theorem exists_chartGeodesic_germ (hw : SmoothWeight M w) (i : ℕ) {q : ℂ} (hq : q ∈ (A.chart i).target)
    (v₀ : ℂ) :
    ∃ z v : ℝ → ℂ, z 0 = q ∧ v 0 = v₀ ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), z t ∈ (A.chart i).target ∧ HasDerivAt z (v t) t ∧
        HasDerivAt v (geodesicAcceleration w i (z t) (v t)) t := by
  obtain ⟨α, hα₀, ε, hε, hα⟩ :=
    ContDiffAt.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀
      (contDiffAt_chartGeodesicSpray w hw i (q := (q, v₀)) hq) 0
  have hI : 0 ∈ Ioo ((0 : ℝ) - ε) (0 + ε) := by simpa using hε
  have hContinuity : ContinuousAt (fun t => (α t).1) 0 :=
    continuous_fst.continuousAt.comp (hα 0 hI).continuousAt
  have hNear : ∀ᶠ t in 𝓝 (0 : ℝ), (α t).1 ∈ (A.chart i).target := by
    apply hContinuity.preimage_mem_nhds
    simpa only [hα₀] using (A.chart i).open_target.mem_nhds hq
  refine ⟨fun t => (α t).1, fun t => (α t).2, congrArg Prod.fst hα₀, congrArg Prod.snd hα₀, ?_⟩
  filter_upwards [hNear, isOpen_Ioo.mem_nhds hI] with t ht hTime
  have hh := hα t hTime
  exact ⟨ht, (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hh,
    (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hh⟩

/-- The exact original chart trajectories at a common initial point and
velocity agree on a neighborhood of their initial time. -/
theorem chartGeodesic_germ_unique (hw : SmoothWeight M w) (i : ℕ)
    {α β : ℝ → ℂ × ℂ} {t₀ : ℝ} (hInit : α t₀ = β t₀)
    (hTarget : (α t₀).1 ∈ (A.chart i).target)
    (hα : ∀ᶠ t in 𝓝 t₀, HasDerivAt α (chartGeodesicSpray w i (α t)) t)
    (hβ : ∀ᶠ t in 𝓝 t₀, HasDerivAt β (chartGeodesicSpray w i (β t)) t) : α =ᶠ[𝓝 t₀] β := by
  have hACont := (hα.self_of_nhds).continuousAt
  have hBCont := (hβ.self_of_nhds).continuousAt
  obtain ⟨K, U, hU, hLip⟩ := (contDiffAt_chartGeodesicSpray w hw i hTarget).exists_lipschitzOnWith
  have hAIn : ∀ᶠ t in 𝓝 t₀, α t ∈ U := hACont.preimage_mem_nhds hU
  have hBIn : ∀ᶠ t in 𝓝 t₀, β t ∈ U := hBCont.preimage_mem_nhds (hInit ▸ hU)
  exact ODE_solution_unique_of_eventually (v := fun _ => chartGeodesicSpray w i)
    (s := fun _ => U) (Eventually.of_forall (fun _ => hLip)) (hα.and hAIn) (hβ.and hBIn) hInit

end WP.V5.Geometry.ConformalNormal.MetricConstruction
