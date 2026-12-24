import Papers.WP.Proof.Spectral.OriginalNeumannForm.DomainGradientLocalComparison
import Papers.WP.Proof.Spectral.OriginalWeakForm.FundamentalDomainCauchy

/-! Propagation of a subsequential normalized-gradient limit through the
original fundamental-domain orbit cover of the actual domain. -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set Metric
open scoped UpperHalfPlane MatrixGroups ENNReal Topology

namespace WP.V5.Spectral.OriginalNeumannForm

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Spectral.OriginalWeakForm

/-- The a.e. deck-distance version of the fundamental-domain Cauchy transfer. -/
theorem ae_cauchySeq_of_ae_deck_distance {G X E : Type*} [Group G] [Countable G] [MulAction G X]
    [MeasurableSpace X] [MeasurableConstSMul G X] {μ : Measure X}
    [SMulInvariantMeasure G X μ] [PseudoMetricSpace E] {D : Set X} (hD : IsFundamentalDomain G D μ)
    (hs : MeasurableSet D) (w : ℕ → X → E)
    (hInvariance : ∀ (g : G) (i j : ℕ), ∀ᵐ z ∂μ,
      dist (w i (g • z)) (w j (g • z)) = dist (w i z) (w j z))
    (hOn : ∀ᵐ z ∂μ.restrict D, CauchySeq (fun n => w n z)) :
    ∀ᵐ z ∂μ, CauchySeq (fun n => w n z) := by
  have hOn' := (ae_restrict_iff' hs).mp hOn
  have hAll : ∀ᵐ z ∂μ, ∀ g : G, g • z ∈ D → CauchySeq (fun n => w n (g • z)) :=
    ae_all_iff.mpr fun g => (measurePreserving_smul (μ := μ) g).quasiMeasurePreserving.ae hOn'
  have hInv : ∀ᵐ z ∂μ, ∀ (g : G) (i j : ℕ),
      dist (w i (g • z)) (w j (g • z)) = dist (w i z) (w j z) :=
    ae_all_iff.mpr (fun g => ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => hInvariance g i j)
  filter_upwards [hAll,hInv,hD.ae_covers] with z hz hzi ⟨g,hg⟩
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (hz g hg) ε hε
  exact ⟨N, fun i hi j hj => hzi g i j ▸ hN i hi j hj⟩

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (C : Set ℍ)
  (hI : (interior C).Nonempty)

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- Difference of genuine domain lifts with their original weak derivatives. -/
theorem domainWeakGradient_sub {u v : Space Γ C → ℂ} {gx gy hx hy : Plane → ℂ}
    (hU : WeakGradientOn (planeInterior C) (domainPlaneLift Γ C hI u) gx gy)
    (hV : WeakGradientOn (planeInterior C) (domainPlaneLift Γ C hI v) hx hy) :
    WeakGradientOn (planeInterior C) (domainPlaneLift Γ C hI (u - v)) (gx - hx) (gy - hy) := by
  have h := weakGradient_add (planeInterior_isOpen C) hU (weakGradient_smul hV (-1 : ℂ))
  have hN : domainPlaneLift Γ C hI (-v) = -domainPlaneLift Γ C hI v := by
    simpa only [neg_one_smul] using domainPlaneLift_smul Γ C hI (-1 : ℂ) v
  rw [sub_eq_add_neg, domainPlaneLift_add, hN]
  simpa only [sub_eq_add_neg, neg_one_smul] using h

private theorem deck_dist_domainNormalizedGradient (hInv : Invariant Γ C)
    (hgeo : LocallyGeodesicBoundary C) {u v : Space Γ C → ℂ} {gx gy hx hy : Plane → ℂ}
    (hU : WeakGradientOn (planeInterior C) (domainPlaneLift Γ C hI u) gx gy)
    (hV : WeakGradientOn (planeInterior C) (domainPlaneLift Γ C hI v) hx hy) (γ : Γ) :
    ∀ᵐ z : ℍ ∂volume,
      dist (C.indicator (normalizedWeakGradient gx gy) (γ • z))
        (C.indicator (normalizedWeakGradient hx hy) (γ • z)) =
      dist (C.indicator (normalizedWeakGradient gx gy) z) (C.indicator (normalizedWeakGradient hx hy) z) := by
  have hE := actual_domain_weak_density_deck_invariant Γ C hInv hI hgeo (u - v) (gx - hx) (gy - hy)
    (domainWeakGradient_sub Γ C hI hU hV) γ
  filter_upwards [hE] with z hz
  by_cases hzC : z ∈ C
  · have hgC := hInv γ z hzC
    rw [indicator_of_mem hzC, indicator_of_mem hzC, indicator_of_mem hgC, indicator_of_mem hgC, dist_eq_norm,
      dist_eq_norm]
    change ‖(normalizedWeakGradient gx gy - normalizedWeakGradient hx hy) (γ • z)‖ =
      ‖(normalizedWeakGradient gx gy - normalizedWeakGradient hx hy) z‖
    rw [← normalizedWeakGradient_sub gx gy hx hy]
    rw [indicator_of_mem hzC, indicator_of_mem hgC] at hz
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    apply (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (sq_nonneg _)).mp
    simpa only [norm_normalizedWeakGradient_sq, planeCoordinates] using hz
  · have hγC : γ • z ∉ C := fun h => hzC (by simpa only [inv_smul_smul] using hInv γ⁻¹ (γ • z) h)
    rw [indicator_of_notMem hzC, indicator_of_notMem hzC, indicator_of_notMem hγC, indicator_of_notMem hγC]

set_option maxHeartbeats 1200000 in
/-- From a strong `L²` sequence of the actual weak gradient representatives,
one subsequence has the same a.e. normalized limit over the entire original domain. -/
theorem exists_domainGradient_aeLimit (hInv : Invariant Γ C) (hc : IsClosed C) (hgeo : LocallyGeodesicBoundary C)
    (u : ℕ → Space Γ C → ℂ) (gx gy : ℕ → Plane → ℂ)
    (hw : ∀ n, WeakGradientOn (planeInterior C) (domainPlaneLift Γ C hI (u n)) (gx n) (gy n))
    (g : DomainGradientLp Γ C)
    (hL : ∀ n, MemLp (normalizedWeakGradient (gx n) (gy n)) 2 (domainGradientMeasure Γ C))
    (hT : Tendsto (fun n => (hL n).toLp (normalizedWeakGradient (gx n) (gy n))) atTop (𝓝 g)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ v : ℍ → GradientPair,
      (∀ᵐ z : ℍ ∂volume, z ∈ C → Tendsto (fun n => normalizedWeakGradient (gx (k n)) (gy (k n)) z)
        atTop (𝓝 (v z))) ∧ v =ᵐ[domainGradientMeasure Γ C] g := by
  let D := OrbitSurface.fundamentalDomain Γ
  let ρ := (volume : Measure ℍ).restrict D
  let W (n : ℕ) := normalizedWeakGradient (gx n) (gy n)
  obtain ⟨k,hk,hK⟩ := (tendstoInMeasure_of_tendsto_Lp hT).exists_seq_tendsto_ae
  have hR : ∀ᵐ z ∂domainGradientMeasure Γ C, ∀ n, (hL n).toLp (W n) z = W n z :=
    ae_all_iff.mpr fun n => (hL n).coeFn_toLp
  have hKe : ∀ᵐ z ∂domainGradientMeasure Γ C, Tendsto (fun n => W (k n) z) atTop (𝓝 (g z)) := by
    filter_upwards [hK,hR] with z hz hr
    have hEq : (fun n => (hL (k n)).toLp (W (k n)) z) = (fun n => W (k n) z) := funext fun n => hr (k n)
    rwa [← hEq]
  let W' (n : ℕ) := C.indicator (W (k n))
  have hRe : ρ.restrict C = domainGradientMeasure Γ C := by
    rw [show ρ = volume.restrict D from rfl, Measure.restrict_restrict hc.measurableSet, inter_comm]
    rfl
  have hKe' : ∀ᵐ z : ℍ ∂ρ, z ∈ C → Tendsto (fun n => W (k n) z) atTop (𝓝 (g z)) :=
    (ae_restrict_iff' hc.measurableSet).mp (hRe.symm ▸ hKe)
  have hKc : ∀ᵐ z : ℍ ∂ρ, CauchySeq (fun n => W' n z) := by
    filter_upwards [hKe'] with z hz
    by_cases h : z ∈ C
    · simpa only [W',indicator_of_mem h] using (hz h).cauchySeq
    · simpa only [W',indicator_of_notMem h] using cauchySeq_const (x := (0 : GradientPair))
  let _ : Countable Γ := countable_of_Lindelof_of_discrete
  have hAll : ∀ᵐ z : ℍ ∂volume, CauchySeq (fun n => W' n z) :=
    ae_cauchySeq_of_ae_deck_distance (OrbitSurface.isFundamentalDomain Γ)
      (OrbitSurface.measurable_fundamentalDomain Γ) W'
      (fun γ i j => deck_dist_domainNormalizedGradient Γ C hI hInv hgeo (hw (k i)) (hw (k j)) γ) hKc
  classical
  let v (z : ℍ) := if h : CauchySeq (fun n => W' n z) then (cauchySeq_tendsto_of_complete h).choose else 0
  have hV : ∀ᵐ z : ℍ ∂volume, z ∈ C → Tendsto (fun n => W (k n) z) atTop (𝓝 (v z)) := by
    filter_upwards [hAll] with z hz hzC
    simpa only [v,dite_eq_left hz,W',indicator_of_mem hzC] using (cauchySeq_tendsto_of_complete hz).choose_spec
  refine ⟨k,hk,v,hV,?_⟩
  have hDle : domainGradientMeasure Γ C ≤ ρ := by
    exact Measure.restrict_mono inter_subset_left le_rfl
  have hCmem : ∀ᵐ z ∂domainGradientMeasure Γ C, z ∈ C :=
    (ae_restrict_mem ((OrbitSurface.measurable_fundamentalDomain Γ).inter hc.measurableSet)).mono
      fun _ h => h.2
  filter_upwards [ae_restrict_of_ae hV, (Measure.absolutelyContinuous_of_le hDle).ae_le hKe', hCmem]
    with z hz hz' hC
  exact tendsto_nhds_unique (hz hC) (hz' hC)

end WP.V5.Spectral.OriginalNeumannForm
