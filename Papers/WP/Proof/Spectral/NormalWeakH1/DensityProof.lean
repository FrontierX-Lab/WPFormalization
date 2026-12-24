import Papers.WP.Proof.Spectral.NormalWeakH1.WeakMollification
import Papers.WP.Proof.Spectral.NormalWeakH1.ChartGradient
import Papers.WP.Proof.Spectral.NormalWeakH1.FiniteAtlas
import Papers.WP.Proof.Spectral.NormalWeakH1.DensityTarget
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecificLimits.Basic

/-! Finite smooth approximation in the three original compact normal L² quotients. -/

noncomputable section

section

set_option autoImplicit false
open Function MeasureTheory Set
open scoped ContDiff Manifold Topology

namespace WP.V5.Spectral.NormalWeakH1

open WP.V5.MeasuredGeometry WP.V5.Geometry.ConformalNormal WP.V5.Spectral.NetLowCount
open WP.V5.Stage1.FermiCollar.ClassicalTargets

private theorem planePoint_eq (p : Plane) : planePoint p = Complex.equivRealProdCLM.symm p :=
  rfl

/-- The original partition multiplier in real coordinates and extended by zero. -/
def normalPatchCutoff (X : ProperPointedMeasured) (G : ConformalRealization X)
    (i : ℕ) (ρ : X → ℝ) : Plane → ℝ := by
  classical
  let _ := G.charts
  exact restrictRealToChart (G.atlas.chart i) ρ ∘ Complex.equivRealProdCLM.symm.toHomeomorph

theorem smooth_real_function_of_contMDiff
    (X : ProperPointedMeasured) (G : ConformalRealization X) {F : X → ℝ}
    (hF : letI := G.charts; ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ F) :
    IsSmoothRealFunction X G F := by
  let _ := G.charts
  let _ := G.analytic
  let _ : IsManifold 𝓘(ℝ, ℂ) ∞ X := isManifold_real_of_complex_analytic
  refine ⟨hF.continuous, fun j ↦ ?_⟩
  have hchart : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
      (G.atlas.chart j).symm (G.atlas.chart j).target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (G.atlas.mem_atlas j))
  exact contMDiffOn_iff_contDiffOn.mp (hF.comp_contMDiffOn hchart)

/-- One original chart patch can be approximated by smooth functions supported
in a fixed compact subset of that same chart, in all three original local norms. -/
theorem exists_real_normal_local_patch
    (X : ProperPointedMeasured) (G : ConformalRealization X)
    (f : X → ℝ) (dx dy : ℕ → Plane → ℝ)
    (h : HasWeakH1Gradient X G f dx dy) (i : ℕ) (ρ : X → ℝ)
    (hρ : letI := G.charts; ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ ρ)
    (hρc : HasCompactSupport ρ)
    (hρs : letI := G.charts; tsupport ρ ⊆ (G.atlas.chart i).source) :
    let q := normalPatchCutoff X G i ρ
    let w := coordinateFunction X G f i
    ∃ K : Set Plane, IsCompact K ∧ tsupport q ⊆ K ∧ K ⊆ coordinateDomain X G i ∧
      ∀ ε : ℝ, 0 < ε →
        ∃ F : Plane → ℝ, ∃ Φ : C(X, ℝ),
          ContDiff ℝ ∞ F ∧ tsupport F ⊆ K ∧ IsSmoothRealFunction X G Φ ∧
          (letI := G.charts; ∀ p : X, Φ p =
            extendRealFromChart (G.atlas.chart i) (F ∘ Complex.equivRealProdCLM) p) ∧
          MemLp (fun p ↦ F p - w p * q p) 2 volume ∧
          MemLp (fun p ↦ fderiv ℝ F p (1, 0) - (dx i p * q p + w p * testX q p)) 2 volume ∧
          MemLp (fun p ↦ fderiv ℝ F p (0, 1) - (dy i p * q p + w p * testY q p)) 2 volume ∧
          (∫ p, (F p - w p * q p)^2) < ε ∧
          (∫ p, (fderiv ℝ F p (1, 0) - (dx i p * q p + w p * testX q p))^2) < ε ∧
          (∫ p, (fderiv ℝ F p (0, 1) - (dy i p * q p + w p * testY q p))^2) < ε := by
  classical
  intro q w
  let _ := G.charts
  let _ := G.analytic
  let e := G.atlas.chart i
  let ι := Complex.equivRealProdCLM
  let qC : ℂ → ℝ := restrictRealToChart e ρ
  have hq : q = qC ∘ ι.symm.toHomeomorph := rfl
  have ⟨hqCd, hqCc, hqCs⟩ := contDiff_actual_chart_cutoff (G.atlas.mem_atlas i) hρ hρc hρs
  have hqD : ContDiff ℝ ∞ q := by
    rw [hq]
    exact hqCd.comp ι.symm.contDiff
  have hqK : HasCompactSupport q := by
    rw [hq]
    exact hqCc.comp_homeomorph ι.symm.toHomeomorph
  have hqS : tsupport q ⊆ coordinateDomain X G i := by
    rw [hq, tsupport_comp_eq_preimage qC ι.symm.toHomeomorph]
    exact fun p hp ↦ hqCs hp
  have hU := coordinateDomain_open X G i
  obtain ⟨r₁, hr₁, hInside⟩ := hqK.exists_cthickening_subset_open hU hqS
  obtain ⟨r₂, hr₂, hCompact⟩ := hqK.exists_isCompact_cthickening
  let r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  let K := Metric.cthickening r (tsupport q)
  have hKC : IsCompact K :=
    hCompact.of_isClosed_subset Metric.isClosed_cthickening
      (Metric.cthickening_mono (min_le_right r₁ r₂) _)
  have hKU : K ⊆ coordinateDomain X G i :=
    (Metric.cthickening_mono (min_le_left r₁ r₂) _).trans hInside
  refine ⟨K, hKC, Metric.self_subset_cthickening _, hKU, fun ε hε ↦ ?_⟩
  obtain ⟨hw, hx, hy, hWG⟩ := h.2.2.2 i
  obtain ⟨F, hFD, hFC, hFS, hE, hEX, hEY⟩ := exists_real_compact_smooth_weak_patch_of_cutoff
    hU hWG hqD hqK hqS (hw _ hqK hqS) (hx _ hqK hqS) (hy _ hqK hqS) hε hr
  let v : ℂ → ℝ := F ∘ ι
  have hvD : ContDiff ℝ ∞ v := hFD.comp ι.contDiff
  have hvC : HasCompactSupport v := hFC.comp_homeomorph ι.toHomeomorph
  have hvS : tsupport v ⊆ e.target := by
    rw [show v = F ∘ ι.toHomeomorph from rfl, tsupport_comp_eq_preimage F ι.toHomeomorph]
    intro z hz
    have hzT := hKU (hFS hz)
    change planePoint (ι z) ∈ e.target at hzT
    simpa only [planePoint_eq, ι, ContinuousLinearEquiv.symm_apply_apply] using hzT
  let g : X → ℝ := extendRealFromChart e v
  have hg := contMDiff_extension_from_actual_chart (G.atlas.mem_atlas i) hvD hvC hvS
  let Φ : C(X, ℝ) := ⟨g, hg.continuous⟩
  have hFm : MemLp F 2 volume := hFD.continuous.memLp_of_hasCompactSupport hFC
  have hFd (v : Plane) : MemLp (fun p ↦ fderiv ℝ F p v) 2 volume :=
    ((hFD.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hFC.fderiv_apply ℝ v)
  have hLoc (u : Plane → ℝ) (hu : MemLp u 2 (volume.restrict (tsupport q))) :
      MemLp (fun p ↦ u p * q p) 2 volume :=
    memLp_mul_of_locally_square_integrable_on_support hqK hu hqD.continuous Subset.rfl
  have hLocD (v : Plane) : MemLp (fun p ↦ w p * fderiv ℝ q p v) 2 volume :=
    memLp_mul_of_locally_square_integrable_on_support hqK (hw _ hqK hqS)
      ((hqD.continuous_fderiv (by simp)).clm_apply continuous_const)
      (tsupport_fderiv_apply_subset ℝ v)
  exact ⟨F, Φ, hFD, hFS, smooth_real_function_of_contMDiff X G hg, fun _ ↦ rfl,
    hFm.sub (hLoc w (hw _ hqK hqS)),
    (hFd (1, 0)).sub ((hLoc (dx i) (hx _ hqK hqS)).add (hLocD (1, 0))),
    (hFd (0, 1)).sub ((hLoc (dy i) (hy _ hqK hqS)).add (hLocD (0, 1))),
    hE, hEX, hEY⟩

end WP.V5.Spectral.NormalWeakH1

end

section

set_option autoImplicit false
open Function Set Filter
open scoped ContDiff Topology Manifold

namespace WP.V5.Spectral.NormalWeakH1

open WP.V5.MeasuredGeometry WP.V5.Geometry.ConformalNormal WP.V5.Spectral.NetLowCount
open WP.V5.Stage1.FermiCollar.ClassicalTargets

theorem coordinateFunction_extended_patch_eqOn
    (X : ProperPointedMeasured) (G : ConformalRealization X) (i : ℕ) (F : Plane → ℝ) :
    letI := G.charts
    let Φ := extendRealFromChart (G.atlas.chart i) (F ∘ Complex.equivRealProdCLM)
    EqOn (coordinateFunction X G Φ i) F (coordinateDomain X G i) := by
  classical
  let _ := G.charts
  let e := G.atlas.chart i
  dsimp only
  intro p hp
  have hz : Complex.equivRealProdCLM.symm p ∈ e.target := hp
  change (extendRealFromChart e (F ∘ Complex.equivRealProdCLM))
    (e.symm (Complex.equivRealProdCLM.symm p)) = F p
  simp only [extendRealFromChart, ite_eq_left (e.map_target hz), comp_apply,
    e.right_inv hz, ContinuousLinearEquiv.apply_symm_apply]

theorem normalPatchCutoff_eqOn
    (X : ProperPointedMeasured) (G : ConformalRealization X) (i : ℕ) (ρ : X → ℝ) :
    EqOn (normalPatchCutoff X G i ρ) (coordinateFunction X G ρ i) (coordinateDomain X G i) := by
  classical
  let _ := G.charts
  intro p hp
  have hz : planePoint p ∈ (G.atlas.chart i).target := hp
  change (if planePoint p ∈ (G.atlas.chart i).target then
    ρ ((G.atlas.chart i).symm (planePoint p)) else 0) = ρ ((G.atlas.chart i).symm (planePoint p))
  rw [ite_eq_left hz]

/-- A zero extension of a compactly supported coordinate function keeps
its topological support wholly inside its own original chart. -/
theorem tsupport_extendRealFromChart_subset {M : Type*} [TopologicalSpace M] [T2Space M]
    (e : OpenPartialHomeomorph M ℂ) {v : ℂ → ℝ}
    (hv : HasCompactSupport v) (hvS : tsupport v ⊆ e.target) :
    tsupport (extendRealFromChart e v) ⊆ e.source := by
  classical
  let K := e.symm '' tsupport v
  have hK : IsCompact K := hv.image_of_continuousOn (e.continuousOn_symm.mono hvS)
  have hKin : K ⊆ e.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact e.map_target (hvS hz)
  apply (closure_minimal ?_ hK.isClosed).trans hKin
  intro p hp
  by_cases h : p ∈ e.source
  · have hp' : e p ∈ support v := by
      simpa only [mem_support, extendRealFromChart, ite_eq_left h] using hp
    exact ⟨e p, subset_tsupport v hp', e.left_inv h⟩
  · exact False.elim (hp (by simp [extendRealFromChart, h]))

theorem normalPatch_support
    (X : ProperPointedMeasured) (G : ConformalRealization X) (i : ℕ)
    (F : Plane → ℝ) (Φ : X → ℝ)
    (hFc : HasCompactSupport F) (hFS : tsupport F ⊆ coordinateDomain X G i)
    (hEq : letI := G.charts; ∀ p : X, Φ p =
      extendRealFromChart (G.atlas.chart i) (F ∘ Complex.equivRealProdCLM) p) :
    letI := G.charts; tsupport Φ ⊆ (G.atlas.chart i).source := by
  let _ := G.charts
  let L := Complex.equivRealProdCLM
  let v : ℂ → ℝ := F ∘ L
  have hv : HasCompactSupport v := hFc.comp_homeomorph L.toHomeomorph
  have hvS : tsupport v ⊆ (G.atlas.chart i).target := by
    rw [show v = F ∘ L.toHomeomorph from rfl, tsupport_comp_eq_preimage F L.toHomeomorph]
    intro z hz
    have hz' := hFS hz
    change L.symm (L z) ∈ (G.atlas.chart i).target at hz'
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hz'
  rw [show Φ = extendRealFromChart (G.atlas.chart i) v from funext hEq]
  exact tsupport_extendRealFromChart_subset (G.atlas.chart i) hv hvS

/-- The actual strong derivatives of the extended smooth patch on its own chart. -/
theorem strongChart_local_patch_derivatives
    (X : ProperPointedMeasured) (G : ConformalRealization X) (i : ℕ)
    (F : Plane → ℝ) (Φ : X → ℝ) (hΦ : IsSmoothRealFunction X G Φ)
    (hEq : letI := G.charts; ∀ p : X, Φ p =
      extendRealFromChart (G.atlas.chart i) (F ∘ Complex.equivRealProdCLM) p)
    {p : Plane} (hp : p ∈ coordinateDomain X G i) :
    strongChartX X G Φ i p = fderiv ℝ F p (1, 0) ∧
    strongChartY X G Φ i p = fderiv ℝ F p (0, 1) := by
  let _ := G.charts
  have ha := coordinateFunction_extended_patch_eqOn X G i F
  have hE : coordinateFunction X G Φ i =ᶠ[𝓝 p] F := by
    filter_upwards [(coordinateDomain_open X G i).mem_nhds hp] with z hz
    exact (hEq _).trans (ha hz)
  rw [strongChartX_eq_fderiv_coordinateFunction X G hΦ i hp,
    strongChartY_eq_fderiv_coordinateFunction X G hΦ i hp, hE.fderiv_eq]
  exact ⟨rfl, rfl⟩

/-- The true derivatives of a compactly localized carrier function vanish
where the carrier function is locally zero. -/
theorem strongChart_zero_off_tsupport
    (X : ProperPointedMeasured) (G : ConformalRealization X) (i : ℕ)
    (Φ : X → ℝ) {p : Plane} (hp : p ∈ coordinateDomain X G i)
    (hZero : letI := G.charts;
      (G.atlas.chart i).symm (planePoint p) ∉ tsupport Φ) :
    strongChartX X G Φ i p = 0 ∧ strongChartY X G Φ i p = 0 := by
  let _ := G.charts
  let e := G.atlas.chart i
  have hz : planePoint p ∈ e.target := hp
  have hC := (e.continuousOn_symm _ hz).continuousAt (e.open_target.mem_nhds hz)
  have hNhds : ∀ᶠ z in 𝓝 (planePoint p), e.symm z ∉ tsupport Φ :=
    hC.preimage_mem_nhds ((isClosed_tsupport Φ).isOpen_compl.mem_nhds hZero)
  have hE : (fun z : ℂ ↦ Φ (e.symm z)) =ᶠ[𝓝 (planePoint p)] (fun _ ↦ (0 : ℝ)) :=
    hNhds.mono fun _ hz' ↦ image_eq_zero_of_notMem_tsupport hz'
  simp only [strongChartX, strongChartY, realChartDerivative, e, hE.fderiv_eq,
    fderiv_const_apply, zero_apply, and_self]

end WP.V5.Spectral.NormalWeakH1

end

section

set_option autoImplicit false
open Function MeasureTheory Set
open scoped ContDiff ENNReal Manifold

namespace WP.V5.Spectral.NormalWeakH1

open WP.V5.MeasuredGeometry WP.V5.Geometry.ConformalNormal WP.V5.Spectral.NetLowCount
open WP.V5.Stage1.FermiCollar.ClassicalTargets

/-- The original local error after multiplication by a smooth real partition
function, with its ordinary product-rule correction. -/
def normalPatchResidual
    (X : ProperPointedMeasured) (G : ConformalRealization X)
    (f : X → ℝ) (dx dy : ℕ → Plane → ℝ) (Φ ρ : X → ℝ) (i : ℕ) (x : X) : ℝ × ℝ :=
  let q := normalPointCoordinate X G i x
  (strongChartX X G Φ i q - ρ x * dx i q - f x * strongChartX X G ρ i q,
   strongChartY X G Φ i q - ρ x * dy i q - f x * strongChartY X G ρ i q)

/-- One scalar component of the literal first-chart normalized gradient error. -/
def firstPatchResidualComponent
    (X : ProperPointedMeasured) (G : ConformalRealization X)
    (f : X → ℝ) (d : ℕ → Plane → ℝ) (Φ ρ : X → ℝ)
    (D : (X → ℝ) → ℕ → Plane → ℝ) (x : X) : ℝ :=
  weakComponent X G (D Φ) x -
    ρ x * weakComponent X G d x - f x * weakComponent X G (D ρ) x

/-- The chart-invariant squared gradient discrepancy for a localized patch.
The null exception comes only from the original weak representatives. -/
theorem ae_normal_patch_gradient_energy_across_charts
    (X : ProperPointedMeasured) (G : ConformalRealization X)
    (f : X → ℝ) (dx dy : ℕ → Plane → ℝ) (Φ ρ : X → ℝ)
    (h : HasWeakH1Gradient X G f dx dy)
    (hΦ : IsSmoothRealFunction X G Φ) (hρ : IsSmoothRealFunction X G ρ) (i j : ℕ) :
    letI := G.charts
    ∀ᵐ x ∂X.measure.restrict (G.atlas.chart j).source,
      x ∈ (G.atlas.chart i).source →
      let u := normalPatchResidual X G f dx dy Φ ρ i x
      let v := normalPatchResidual X G f dx dy Φ ρ j x
      let wi := G.weight.weight i ((G.atlas.chart i) x)
      let wj := G.weight.weight j ((G.atlas.chart j) x)
      (v.1 / Real.sqrt wj)^2 + (v.2 / Real.sqrt wj)^2 = (u.1 ^ 2 + u.2 ^ 2) / wi := by
  let _ := G.charts
  let _ := G.analytic
  filter_upwards [ae_normal_weak_components_on_carrier X G f dx dy h i j,
    ae_restrict_mem (G.atlas.chart j).open_source.measurableSet] with x hWeak hj
  intro hi
  let q := normalPointCoordinate X G j x
  let p := normalPointCoordinate X G i x
  let e := normalPlaneTransition X G i j
  have hq : q ∈ e.target := normalPointCoordinate_in_overlap X G i j x hi hj
  have hp : e.symm q = p := normalPointCoordinate_inverse_change X G i j x hj
  obtain ⟨hΦX, hΦY⟩ := strong_normal_coordinates_overlap X G hΦ i j q hq
  obtain ⟨hρX, hρY⟩ := strong_normal_coordinates_overlap X G hρ i j q hq
  obtain ⟨hWX, hWY⟩ := hWeak hi
  let a := fderiv ℝ e.symm q (1, 0)
  let b := fderiv ℝ e.symm q (0, 1)
  let u := normalPatchResidual X G f dx dy Φ ρ i x
  let v := normalPatchResidual X G f dx dy Φ ρ j x
  have hX : v.1 = a.1 * u.1 + a.2 * u.2 := by
    dsimp only [u, v, normalPatchResidual]
    change strongChartX X G Φ j q - ρ x * dx j q - f x * strongChartX X G ρ j q = _
    rw [hΦX, hρX, hWX, hp]
    ring
  have hY : v.2 = b.1 * u.1 + b.2 * u.2 := by
    dsimp only [u, v, normalPatchResidual]
    change strongChartY X G Φ j q - ρ x * dy j q - f x * strongChartY X G ρ j q = _
    rw [hΦY, hρY, hWY, hp]
    ring
  let iChart := G.atlas.chart i
  let jChart := G.atlas.chart j
  let T := jChart.symm.trans iChart
  let z := jChart x
  have hz : z ∈ T.source := by
    refine ⟨jChart.map_source hj, ?_⟩
    change jChart.symm (jChart x) ∈ iChart.source
    rwa [jChart.left_inv hj]
  have hTc : ContDiffOn ℂ ω T T.source :=
    analytic_atlas_transition (G.atlas.mem_atlas j) (G.atlas.mem_atlas i)
  have hdz := (hTc.differentiableOn (by simp) z hz).differentiableAt
    (T.open_source.mem_nhds hz)
  have hzEq : Complex.equivRealProdCLM.symm q = z :=
    Complex.equivRealProdCLM.symm_apply_apply z
  let wi := G.weight.weight i (iChart x)
  let wj := G.weight.weight j z
  have hwi : 0 < wi := G.weight.positive i _ (iChart.map_source hi)
  have hwj : 0 < wj := G.weight.positive j _ (jChart.map_source hj)
  have hW : wj = wi * ‖deriv T (Complex.equivRealProdCLM.symm q)‖ ^ 2 := by
    rw [hzEq]
    have H := G.weight.transition j i z hz
    change wj = G.weight.weight i (iChart (jChart.symm (jChart x))) * ‖deriv T z‖ ^ 2 at H
    rwa [jChart.left_inv hj] at H
  change (v.1 / Real.sqrt wj)^2 + (v.2 / Real.sqrt wj)^2 = (u.1 ^ 2 + u.2 ^ 2) / wi
  rw [hX, hY]
  have hInv : e.symm = realPlaneConformalChange T := normalPlaneTransition_symm X G i j
  dsimp only [a, b]
  rw [hInv]
  have hpD : DifferentiableAt ℂ T (Complex.equivRealProdCLM.symm q) := by
    rw [hzEq]
    exact hdz
  exact normalized_realPlaneConformalChange_energy T hpD u.1 u.2 wj wi hwj hwi hW

/-- The first-chart selector in the frozen definition gives the same squared
error as any chart containing the point, almost everywhere. -/
theorem ae_first_patch_gradient_energy
    (X : ProperPointedMeasured) (G : ConformalRealization X)
    (f : X → ℝ) (dx dy : ℕ → Plane → ℝ) (Φ ρ : X → ℝ)
    (h : HasWeakH1Gradient X G f dx dy)
    (hΦ : IsSmoothRealFunction X G Φ) (hρ : IsSmoothRealFunction X G ρ) (i : ℕ) :
    letI := G.charts
    ∀ᵐ x ∂X.measure.restrict (G.atlas.chart i).source,
      let u := normalPatchResidual X G f dx dy Φ ρ i x
      let rx := firstPatchResidualComponent X G f dx Φ ρ (strongChartX X G) x
      let ry := firstPatchResidualComponent X G f dy Φ ρ (strongChartY X G) x
      rx^2 + ry^2 = (u.1 ^ 2 + u.2 ^ 2) /
        G.weight.weight i ((G.atlas.chart i) x) := by
  let _ := G.charts
  apply (ae_restrict_iff' (G.atlas.chart i).open_source.measurableSet).2
  have hAll := ae_all_iff.2 fun j : ℕ ↦
    (ae_restrict_iff' (G.atlas.chart j).open_source.measurableSet).1
      (ae_normal_patch_gradient_energy_across_charts X G f dx dy Φ ρ h hΦ hρ i j)
  filter_upwards [hAll] with x hx
  intro hi
  let j := chartIndex G.atlas x
  let u := normalPatchResidual X G f dx dy Φ ρ i x
  let v := normalPatchResidual X G f dx dy Φ ρ j x
  let wj := G.weight.weight j ((G.atlas.chart j) x)
  have hj := chartIndex_mem G.atlas x
  have h1 : firstPatchResidualComponent X G f dx Φ ρ (strongChartX X G) x =
      v.1 / Real.sqrt wj := by
    dsimp only [firstPatchResidualComponent, weakComponent, pointWeight, v, wj,
      normalPatchResidual, normalPointCoordinate, j]
    simp only [Complex.equivRealProdCLM_apply]
    ring
  have h2 : firstPatchResidualComponent X G f dy Φ ρ (strongChartY X G) x =
      v.2 / Real.sqrt wj := by
    dsimp only [firstPatchResidualComponent, weakComponent, pointWeight, v, wj,
      normalPatchResidual, normalPointCoordinate, j]
    simp only [Complex.equivRealProdCLM_apply]
    ring
  dsimp only
  rw [h1, h2]
  exact hx j hj hi

end WP.V5.Spectral.NormalWeakH1

end

section

set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology

namespace WP.V5.Spectral.NormalWeakH1

theorem realL2_norm_sq_eq_integral {M : Type*} [MeasurableSpace M]
    {μ : Measure M} {f : M → ℝ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖^2 = ∫ p, (f p)^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with p hp
  rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, hp]

/-- A finite nonnegative squared integral supplies genuine square
integrability of the original representative. -/
theorem realMemLp_of_lintegral_sq_lt_top {M : Type*} [MeasurableSpace M]
    {μ : Measure M} {f : M → ℝ} (hfm : AEStronglyMeasurable f μ)
    (h : (∫⁻ p, ENNReal.ofReal ((f p)^2) ∂μ) < ⊤) :
    MemLp f 2 μ := by
  have hI : Integrable (fun p ↦ (f p)^2) μ :=
    (lintegral_ofReal_ne_top_iff_integrable (hfm.pow 2) (ae_of_all _ fun _ ↦ sq_nonneg _)).1 h.ne
  exact (memLp_two_iff_integrable_sq_norm hfm).2
    (by simpa only [Real.norm_eq_abs, sq_abs] using hI)

/-- An actual squared integral tending to zero gives convergence in the same
real L² quotient, preserving the supplied target representative. -/
theorem tendsto_realL2_of_integral_sq_error
    {M : Type*} [MeasurableSpace M] {μ : Measure M}
    {f : ℕ → M → ℝ} {g : M → ℝ} (hf : ∀ n, MemLp (f n) 2 μ) (hg : MemLp g 2 μ)
    (h : Tendsto (fun n ↦ ∫ p, (f n p - g p)^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (hf n).toLp (f n)) atTop (𝓝 (hg.toLp g)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (h.eventually (gt_mem_nhds (sq_pos_of_pos hε)))
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm, ← MemLp.toLp_sub (hf n) hg]
  have hsq := realL2_norm_sq_eq_integral ((hf n).sub hg)
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp (hsq.trans_lt (hN n hn))

/-- The actual squared error of a finite sum is controlled by the sum of
the individual squared errors. -/
theorem integral_sq_finset_sum_error_le
    {M ι : Type*} [MeasurableSpace M] {μ : Measure M} (s : Finset ι) (f : ι → M → ℝ)
    (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    (∫ p, (∑ i ∈ s, f i p)^2 ∂μ) ≤
      (s.card : ℝ) * ∑ i ∈ s, ∫ p, (f i p)^2 ∂μ := by
  have hSum := memLp_finsetSum' (s := s) hf
  have hInt (i : ι) (hi : i ∈ s) : Integrable (fun p ↦ (f i p)^2) μ :=
    (hf i hi).integrable_sq
  calc
    _ ≤ ∫ p, (s.card : ℝ) * ∑ i ∈ s, (f i p)^2 ∂μ := by
      have hSumSq : Integrable (fun p ↦ (∑ i ∈ s, f i p)^2) μ := by
        simpa only [Finset.sum_apply] using hSum.integrable_sq
      apply integral_mono hSumSq ((integrable_finsetSum s hInt).const_mul _)
      intro p
      exact sq_sum_le_card_mul_sum_sq
    _ = _ := by rw [integral_const_mul, integral_finsetSum s hInt]

end WP.V5.Spectral.NormalWeakH1

end

section

set_option autoImplicit false
open Function Filter MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace WP.V5.Spectral.NormalWeakH1

open WP.V5.MeasuredGeometry WP.V5.Geometry.ConformalNormal WP.V5.Spectral.NetLowCount
open WP.V5.Stage1.FermiCollar.ClassicalTargets

private theorem normal_chart_weight_bounded
    (X : ProperPointedMeasured) (G : ConformalRealization X) (i : ℕ)
    {K : Set Plane} (hKc : IsCompact K) (hK : K ⊆ coordinateDomain X G i) :
    letI := G.charts
    ∃ C : ℝ, 1 ≤ C ∧ ∀ p ∈ K, G.weight.weight i (planePoint p) ≤ C := by
  let _ := G.charts
  have hP : (planePoint : Plane → ℂ) = Complex.equivRealProdCLM.symm := rfl
  have hW : ContinuousOn (G.weight.weight i ∘ planePoint) K :=
    (G.weight.continuous i).comp (hP.symm ▸ Complex.equivRealProdCLM.symm.continuous.continuousOn)
      hK
  obtain ⟨B, hB⟩ := hKc.exists_bound_of_continuousOn hW
  refine ⟨max 1 B, le_max_left _ _, fun p hp ↦ ?_⟩
  have hAbs : |G.weight.weight i (planePoint p)| ≤ B := by
    simpa only [Real.norm_eq_abs, comp_apply] using hB p hp
  exact (le_abs_self _).trans (hAbs.trans (le_max_right _ _))

private theorem lintegral_eq_restrict_of_nonneg_zero_compl
    {M : Type*} [MeasurableSpace M] {μ : Measure M} {S : Set M}
    (hS : MeasurableSet S) {P : M → ℝ≥0∞} (hZero : ∀ x, x ∉ S → P x = 0) :
    (∫⁻ x, P x ∂μ) = ∫⁻ x in S, P x ∂μ := by
  have hComp : (∫⁻ x in Sᶜ, P x ∂μ) = 0 := lintegral_eq_zero_of_ae_eq_zero
    ((ae_restrict_mem hS.compl).mono fun x hx ↦ hZero x hx)
  rw [← lintegral_add_compl P hS, hComp, add_zero]

private theorem normal_mass_error_lintegral_le
    (X : ProperPointedMeasured) (G : ConformalRealization X) (i : ℕ) (f ρ Φ : X → ℝ)
    (F : Plane → ℝ) {K : Set Plane}
    (hFK : tsupport F ⊆ K) (hqK : tsupport (normalPatchCutoff X G i ρ) ⊆ K)
    (hρS : letI := G.charts; tsupport ρ ⊆ (G.atlas.chart i).source)
    (hΦ : letI := G.charts; ∀ x : X, Φ x =
      extendRealFromChart (G.atlas.chart i) (F ∘ Complex.equivRealProdCLM) x)
    (C : ℝ) (hC : letI := G.charts; ∀ p ∈ K, G.weight.weight i (planePoint p) ≤ C) :
    let q := normalPatchCutoff X G i ρ
    let w := coordinateFunction X G f i
    (∫⁻ x, ENNReal.ofReal ((Φ x - ρ x * f x)^2) ∂X.measure) ≤
      ENNReal.ofReal C * ∫⁻ p, ENNReal.ofReal ((F p - w p * q p)^2) := by
  classical
  let _ := G.charts
  let _ := G.analytic
  intro q w
  let e := G.atlas.chart i
  let P : X → ℝ≥0∞ := fun x ↦ ENNReal.ofReal ((Φ x - ρ x * f x)^2)
  let R : Plane → ℝ≥0∞ := fun p ↦ ENNReal.ofReal ((F p - w p * q p)^2)
  have hZero (x : X) (hx : x ∉ e.source) : P x = 0 := by
    have hρ0 : ρ x = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hρS h))
    have hΦ0 : Φ x = 0 := by
      rw [hΦ x]
      simp [e, extendRealFromChart, hx]
    simp [P, hρ0, hΦ0]
  calc
    _ = ∫⁻ x in e.source, P x ∂X.measure :=
      lintegral_eq_restrict_of_nonneg_zero_compl e.open_source.measurableSet hZero
    _ = ∫⁻ p in coordinateDomain X G i,
        ENNReal.ofReal (G.weight.weight i (planePoint p)) * P (e.symm (planePoint p)) := by
      rw [G.area_eq]
      exact normal_area_plane_lintegral G.atlas G.weight i P
    _ = ∫⁻ p in coordinateDomain X G i, ENNReal.ofReal (G.weight.weight i (planePoint p)) * R p := by
      apply setLIntegral_congr_fun (coordinateDomain_open X G i).measurableSet
      intro p hp
      have hEv := (hΦ (e.symm (planePoint p))).trans
        (coordinateFunction_extended_patch_eqOn X G i F hp)
      have hqρ : q p = ρ (e.symm (planePoint p)) := normalPatchCutoff_eqOn X G i ρ hp
      have hw : w p = f (e.symm (planePoint p)) := rfl
      dsimp only [P, R]
      rw [hEv, hqρ, hw, mul_comm (ρ (e.symm (planePoint p))) (f (e.symm (planePoint p)))]
    _ ≤ ∫⁻ p in coordinateDomain X G i, ENNReal.ofReal C * R p := by
      apply setLIntegral_mono' (coordinateDomain_open X G i).measurableSet
      intro p hp
      by_cases hk : p ∈ K
      · exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hC p hk)) bot_le
      · have hF0 : F p = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hk (hFK h))
        have hq0 : q p = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hk (hqK h))
        simp [R, hF0, hq0]
    _ ≤ ∫⁻ p, ENNReal.ofReal C * R p := setLIntegral_le_lintegral _ _
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

private theorem strong_first_components_zero_off_tsupport
    (X : ProperPointedMeasured) (G : ConformalRealization X) (Φ : X → ℝ)
    {x : X} (hZero : x ∉ tsupport Φ) :
    weakComponent X G (strongChartX X G Φ) x = 0 ∧
      weakComponent X G (strongChartY X G Φ) x = 0 := by
  let _ := G.charts
  let j := chartIndex G.atlas x
  let e := G.atlas.chart j
  let p := normalPointCoordinate X G j x
  have hx : x ∈ e.source := chartIndex_mem G.atlas x
  have hz : planePoint p = e x :=
    Complex.equivRealProdCLM.symm_apply_apply (e x)
  have hp : p ∈ coordinateDomain X G j := by
    change planePoint p ∈ e.target
    rw [hz]
    exact e.map_source hx
  have hZero' : e.symm (planePoint p) ∉ tsupport Φ := by
    rwa [hz, e.left_inv hx]
  have ⟨hX, hY⟩ := strongChart_zero_off_tsupport X G j Φ hp hZero'
  change strongChartX X G Φ j p / Real.sqrt (pointWeight G.weight x) = 0 ∧
    strongChartY X G Φ j p / Real.sqrt (pointWeight G.weight x) = 0
  simp only [hX, hY, zero_div, and_self]

/-- The actual squared normalized cotangent errors are controlled by the two
unweighted local squared errors, using the original area and exact weights. -/
private theorem normal_gradient_error_lintegral_le
    (X : ProperPointedMeasured) (G : ConformalRealization X) (i : ℕ)
    (f ρ Φ : X → ℝ) (dx dy : ℕ → Plane → ℝ) (F : Plane → ℝ)
    (h : HasWeakH1Gradient X G f dx dy)
    (hρ : IsSmoothRealFunction X G ρ) (hΦ : IsSmoothRealFunction X G Φ)
    (hρS : letI := G.charts; tsupport ρ ⊆ (G.atlas.chart i).source)
    (hΦS : letI := G.charts; tsupport Φ ⊆ (G.atlas.chart i).source)
    (hEq : letI := G.charts; ∀ x : X, Φ x =
      extendRealFromChart (G.atlas.chart i) (F ∘ Complex.equivRealProdCLM) x) :
    let rx := firstPatchResidualComponent X G f dx Φ ρ (strongChartX X G)
    let ry := firstPatchResidualComponent X G f dy Φ ρ (strongChartY X G)
    let q := normalPatchCutoff X G i ρ
    let w := coordinateFunction X G f i
    (∫⁻ x, ENNReal.ofReal ((rx x)^2 + (ry x)^2) ∂X.measure) ≤
      ∫⁻ p, ENNReal.ofReal
        ((fderiv ℝ F p (1, 0) - (dx i p * q p + w p * testX q p))^2 +
         (fderiv ℝ F p (0, 1) - (dy i p * q p + w p * testY q p))^2) := by
  let _ := G.charts
  let _ := G.analytic
  intro rx ry q w
  let e := G.atlas.chart i
  let P : X → ℝ≥0∞ := fun x ↦ ENNReal.ofReal ((rx x)^2 + (ry x)^2)
  let r := normalPatchResidual X G f dx dy Φ ρ i
  let Q : X → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal (((r x).1^2 + (r x).2^2) / G.weight.weight i (e x))
  let R : Plane → ℝ≥0∞ := fun p ↦ ENNReal.ofReal
    ((fderiv ℝ F p (1, 0) - (dx i p * q p + w p * testX q p))^2 +
     (fderiv ℝ F p (0, 1) - (dy i p * q p + w p * testY q p))^2)
  have hZero (x : X) (hx : x ∉ e.source) : P x = 0 := by
    have hρ0 : x ∉ tsupport ρ := fun h ↦ hx (hρS h)
    have hΦ0 : x ∉ tsupport Φ := fun h ↦ hx (hΦS h)
    have ⟨hρX, hρY⟩ := strong_first_components_zero_off_tsupport X G ρ hρ0
    have ⟨hΦX, hΦY⟩ := strong_first_components_zero_off_tsupport X G Φ hΦ0
    have hz : ρ x = 0 := image_eq_zero_of_notMem_tsupport hρ0
    simp [P, rx, ry, firstPatchResidualComponent, hρX, hρY, hΦX, hΦY, hz]
  have hAE : P =ᵐ[X.measure.restrict e.source] Q := by
    filter_upwards [ae_first_patch_gradient_energy X G f dx dy Φ ρ h hΦ hρ i] with x hx
    exact congrArg ENNReal.ofReal hx
  calc
    _ = ∫⁻ x in e.source, P x ∂X.measure :=
      lintegral_eq_restrict_of_nonneg_zero_compl e.open_source.measurableSet hZero
    _ = ∫⁻ x in e.source, Q x ∂X.measure := lintegral_congr_ae hAE
    _ = ∫⁻ p in coordinateDomain X G i,
        ENNReal.ofReal (G.weight.weight i (planePoint p)) * Q (e.symm (planePoint p)) := by
      rw [G.area_eq]
      exact normal_area_plane_lintegral G.atlas G.weight i Q
    _ = ∫⁻ p in coordinateDomain X G i, R p := by
      apply setLIntegral_congr_fun (coordinateDomain_open X G i).measurableSet
      intro p hp
      have hz : planePoint p ∈ e.target := hp
      let x := e.symm (planePoint p)
      have hPoint : normalPointCoordinate X G i x = p := by
        change Complex.equivRealProdCLM (e (e.symm (planePoint p))) = _
        rw [e.right_inv hz]
        exact Complex.equivRealProdCLM.apply_symm_apply p
      have hρval : ρ x = q p := (normalPatchCutoff_eqOn X G i ρ hp).symm
      have hρEq : q =ᶠ[𝓝 p] coordinateFunction X G ρ i := by
        filter_upwards [(coordinateDomain_open X G i).mem_nhds hp] with z hz'
        exact normalPatchCutoff_eqOn X G i ρ hz'
      have hρX : strongChartX X G ρ i p = testX q p := by
        rw [strongChartX_eq_fderiv_coordinateFunction X G hρ i hp, ← hρEq.fderiv_eq]
        rfl
      have hρY : strongChartY X G ρ i p = testY q p := by
        rw [strongChartY_eq_fderiv_coordinateFunction X G hρ i hp, ← hρEq.fderiv_eq]
        rfl
      have ⟨hFX, hFY⟩ := strongChart_local_patch_derivatives X G i F Φ hΦ hEq hp
      have hW : 0 < G.weight.weight i (planePoint p) := G.weight.positive i _ hz
      change ENNReal.ofReal (G.weight.weight i (planePoint p)) *
        ENNReal.ofReal (((r x).1^2 + (r x).2^2) / G.weight.weight i (e x)) = R p
      rw [show e x = planePoint p from e.right_inv hz, ← ENNReal.ofReal_mul hW.le]
      congr 1
      dsimp only [r, normalPatchResidual]
      rw [hPoint, hFX, hFY, hρX, hρY, hρval]
      change G.weight.weight i (planePoint p) *
        (((fderiv ℝ F p (1, 0) - q p * dx i p - w p * testX q p)^2 +
          (fderiv ℝ F p (0, 1) - q p * dy i p - w p * testY q p)^2) /
          G.weight.weight i (planePoint p)) =
        (fderiv ℝ F p (1, 0) - (dx i p * q p + w p * testX q p))^2 +
        (fderiv ℝ F p (0, 1) - (dy i p * q p + w p * testY q p))^2
      field_simp [hW.ne']
      ring
    _ ≤ ∫⁻ p, R p := setLIntegral_le_lintegral _ _

/-- One partition patch of the original weak function approximates all
three components on the original measured carrier. -/
theorem exists_global_normal_patch_approximation
    (X : ProperPointedMeasured) (G : ConformalRealization X)
    (f : X → ℝ) (dx dy : ℕ → Plane → ℝ)
    (h : HasWeakH1Gradient X G f dx dy) (i : ℕ) (ρ : X → ℝ)
    (hρ : letI := G.charts; ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ ρ)
    (hρc : HasCompactSupport ρ)
    (hρs : letI := G.charts; tsupport ρ ⊆ (G.atlas.chart i).source)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ Φ : C(X, ℝ), IsSmoothRealFunction X G Φ ∧
      let rm : X → ℝ := fun x ↦ Φ x - ρ x * f x
      let rx := firstPatchResidualComponent X G f dx Φ ρ (strongChartX X G)
      let ry := firstPatchResidualComponent X G f dy Φ ρ (strongChartY X G)
      MemLp rm 2 X.measure ∧ MemLp rx 2 X.measure ∧ MemLp ry 2 X.measure ∧
      (∫ x, (rm x)^2 ∂X.measure) < ε ∧
      (∫ x, (rx x)^2 ∂X.measure) < ε ∧ (∫ x, (ry x)^2 ∂X.measure) < ε := by
  let _ := G.charts
  let _ := G.analytic
  obtain ⟨K, hKc, hqK, hKin, hLocal⟩ := exists_real_normal_local_patch X G f dx dy h i ρ hρ hρc hρs
  obtain ⟨C, hC, hCW⟩ := normal_chart_weight_bounded X G i hKc hKin
  let δ := ε / (C + 3)
  have hδ : 0 < δ := div_pos hε (by linarith)
  have hεEq : (C + 3) * δ = ε := by
    dsimp [δ]
    field_simp [(show C + 3 ≠ 0 by linarith)]
  obtain ⟨F, Φ, _, hFS, hΦ, hEq, hLm, hLx, hLy, hm, hX, hY⟩ := hLocal δ hδ
  have hFC : HasCompactSupport F := hKc.of_isClosed_subset (isClosed_tsupport F) hFS
  have hΦS := normalPatch_support X G i F Φ hFC (hFS.trans hKin) hEq
  have hρSmooth := smooth_real_function_of_contMDiff X G hρ
  let rm : X → ℝ := fun x ↦ Φ x - ρ x * f x
  let rx := firstPatchResidualComponent X G f dx Φ ρ (strongChartX X G)
  let ry := firstPatchResidualComponent X G f dy Φ ρ (strongChartY X G)
  have hRMass : (∫⁻ x, ENNReal.ofReal ((rm x)^2) ∂X.measure) < ENNReal.ofReal ε := by
    refine (normal_mass_error_lintegral_le X G i f ρ Φ F hFS hqK hρs hEq C hCW).trans_lt ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hLm.integrable_sq (ae_of_all _ fun _ ↦ sq_nonneg _),
      ← ENNReal.ofReal_mul (show 0 ≤ C by linarith)]
    have hCM := mul_lt_mul_of_pos_left hm (show 0 < C by linarith)
    exact (ENNReal.ofReal_lt_ofReal_iff hε).2 (by nlinarith only [hCM, hεEq, hδ])
  have hRGrad : (∫⁻ x, ENNReal.ofReal ((rx x)^2 + (ry x)^2) ∂X.measure) < ENNReal.ofReal ε := by
    refine (normal_gradient_error_lintegral_le X G i f ρ Φ dx dy F h hρSmooth hΦ hρs hΦS hEq).trans_lt ?_
    have hI := hLx.integrable_sq.add hLy.integrable_sq
    have hIL := ofReal_integral_eq_lintegral_ofReal hI
      (ae_of_all _ fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
    have hAdd := integral_add hLx.integrable_sq hLy.integrable_sq
    simp only [Pi.add_apply] at hIL hAdd
    rw [← hIL, hAdd]
    exact (ENNReal.ofReal_lt_ofReal_iff hε).2 (by nlinarith [mul_pos (show C + 1 > 0 by linarith) hδ])
  have hRX : (∫⁻ x, ENNReal.ofReal ((rx x)^2) ∂X.measure) < ENNReal.ofReal ε :=
    (lintegral_mono (fun _ ↦ ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (sq_nonneg _)))).trans_lt hRGrad
  have hRY : (∫⁻ x, ENNReal.ofReal ((ry x)^2) ∂X.measure) < ENNReal.ofReal ε :=
    (lintegral_mono (fun _ ↦ ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (sq_nonneg _)))).trans_lt hRGrad
  have ⟨hAΦx, hAΦy⟩ := measurable_strong_normal_components X G hΦ
  have ⟨hAρx, hAρy⟩ := measurable_strong_normal_components X G hρSmooth
  have hMMeas : AEStronglyMeasurable rm X.measure :=
    Φ.continuous.aestronglyMeasurable.sub (hρ.continuous.aestronglyMeasurable.mul h.1.aestronglyMeasurable)
  have hXMeas : AEStronglyMeasurable rx X.measure :=
    (hAΦx.aestronglyMeasurable.sub
      (hρ.continuous.aestronglyMeasurable.mul h.2.1.aestronglyMeasurable)).sub
      (h.1.aestronglyMeasurable.mul hAρx.aestronglyMeasurable)
  have hYMeas : AEStronglyMeasurable ry X.measure :=
    (hAΦy.aestronglyMeasurable.sub
      (hρ.continuous.aestronglyMeasurable.mul h.2.2.1.aestronglyMeasurable)).sub
      (h.1.aestronglyMeasurable.mul hAρy.aestronglyMeasurable)
  have toL2 (r : X → ℝ) (hR : AEStronglyMeasurable r X.measure)
      (hEst : (∫⁻ x, ENNReal.ofReal ((r x)^2) ∂X.measure) < ENNReal.ofReal ε) :
      MemLp r 2 X.measure ∧ (∫ x, (r x)^2 ∂X.measure) < ε := by
    have hr := realMemLp_of_lintegral_sq_lt_top hR (hEst.trans ENNReal.ofReal_lt_top)
    refine ⟨hr, (ENNReal.ofReal_lt_ofReal_iff hε).1 ?_⟩
    rwa [ofReal_integral_eq_lintegral_ofReal hr.integrable_sq (ae_of_all _ fun _ ↦ sq_nonneg _)]
  obtain ⟨hmL, hmE⟩ := toL2 rm hMMeas hRMass
  obtain ⟨hxL, hxE⟩ := toL2 rx hXMeas hRX
  obtain ⟨hyL, hyE⟩ := toL2 ry hYMeas hRY
  exact ⟨Φ, hΦ, hmL, hxL, hyL, hmE, hxE, hyE⟩

end WP.V5.Spectral.NormalWeakH1

end

section

set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology

namespace WP.V5.Spectral.NormalWeakH1

open WP.V5.MeasuredGeometry WP.V5.Geometry.ConformalNormal WP.V5.Spectral.NetLowCount
open WP.V5.Stage1.FermiCollar.ClassicalTargets

theorem compactWeakH1Density_of_uniform_sq_approximation
    (hApprox :
      ∀ (X : ProperPointedMeasured) [CompactSpace X] [ConnectedSpace X]
        (G : SmoothRealization X) (f : X → ℝ) (dx dy : ℕ → Plane → ℝ),
      HasWeakH1Gradient X G.toConformalRealization f dx dy →
      ∀ ε : ℝ, 0 < ε →
        ∃ Φ : C(X, ℝ),
          IsSmoothRealFunction X G.toConformalRealization Φ ∧
          MemLp Φ 2 X.measure ∧
          let gx := weakComponent X G.toConformalRealization
            (strongChartX X G.toConformalRealization Φ)
          let gy := weakComponent X G.toConformalRealization
            (strongChartY X G.toConformalRealization Φ)
          MemLp gx 2 X.measure ∧ MemLp gy 2 X.measure ∧
          (∫ p, (Φ p - f p)^2 ∂X.measure) < ε ∧
          (∫ p, (gx p - weakComponent X G.toConformalRealization dx p)^2 ∂X.measure) < ε ∧
          (∫ p, (gy p - weakComponent X G.toConformalRealization dy p)^2 ∂X.measure) < ε) :
    CompactWeakH1DensityTarget := by
  intro X _ _ G f dx dy h
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hεpos (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hεzero : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose Φ hs hm hx hy hMass hX hY using fun n ↦ hApprox X G f dx dy h (ε n) (hεpos n)
  refine ⟨Φ, hs, hm, hx, hy, ?_, ?_, ?_⟩
  · apply tendsto_realL2_of_integral_sq_error hm h.1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hεzero ?_ ?_
    · exact Eventually.of_forall fun _ ↦ integral_nonneg (fun _ ↦ sq_nonneg _)
    · exact Eventually.of_forall fun n ↦ (hMass n).le
  · apply tendsto_realL2_of_integral_sq_error hx h.2.1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hεzero ?_ ?_
    · exact Eventually.of_forall fun _ ↦ integral_nonneg (fun _ ↦ sq_nonneg _)
    · exact Eventually.of_forall fun n ↦ (hX n).le
  · apply tendsto_realL2_of_integral_sq_error hy h.2.2.1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hεzero ?_ ?_
    · exact Eventually.of_forall fun _ ↦ integral_nonneg (fun _ ↦ sq_nonneg _)
    · exact Eventually.of_forall fun n ↦ (hY n).le

end WP.V5.Spectral.NormalWeakH1

end

section

set_option autoImplicit false
open Function Filter MeasureTheory Set
open scoped ContDiff Manifold Topology

namespace WP.V5.Spectral.NormalWeakH1

open WP.V5.MeasuredGeometry WP.V5.Geometry.ConformalNormal WP.V5.Spectral.NetLowCount
open WP.V5.Stage1.FermiCollar.ClassicalTargets

private theorem smooth_real_finsetSum
    (X : ProperPointedMeasured) (G : ConformalRealization X) (s : Finset ℕ)
    (u : ℕ → X → ℝ) (hu : ∀ i ∈ s, IsSmoothRealFunction X G (u i)) :
    IsSmoothRealFunction X G (fun p ↦ ∑ i ∈ s, u i p) := by
  let _ := G.charts
  refine ⟨continuous_finsetSum s (fun i hi ↦ (hu i hi).1), fun j ↦ ?_⟩
  exact ContDiffOn.sum (fun i hi ↦ (hu i hi).2 j)

private theorem strong_components_finsetSum
    (X : ProperPointedMeasured) (G : ConformalRealization X) (s : Finset ℕ)
    (u : ℕ → X → ℝ) (hu : ∀ i ∈ s, IsSmoothRealFunction X G (u i)) (p : X) :
    let σ : X → ℝ := fun q ↦ ∑ i ∈ s, u i q
    weakComponent X G (strongChartX X G σ) p =
      ∑ i ∈ s, weakComponent X G (strongChartX X G (u i)) p ∧
    weakComponent X G (strongChartY X G σ) p =
      ∑ i ∈ s, weakComponent X G (strongChartY X G (u i)) p := by
  let _ := G.charts
  intro σ
  let j := chartIndex G.atlas p
  let e := G.atlas.chart j
  let z := e p
  let w := Real.sqrt (pointWeight G.weight p)
  let U (i : ℕ) (ζ : ℂ) := u i (e.symm ζ)
  have hz : z ∈ e.target := e.map_source (chartIndex_mem G.atlas p)
  have hF (i : ℕ) (hi : i ∈ s) : HasFDerivAt (U i) (fderiv ℝ (U i) z) z :=
    (((hu i hi).2 j).differentiableOn (by simp) _ hz).differentiableAt
      (e.open_target.mem_nhds hz) |>.hasFDerivAt
  have hD : fderiv ℝ (fun ζ : ℂ ↦ σ (e.symm ζ)) z = ∑ i ∈ s, fderiv ℝ (U i) z :=
    (HasFDerivAt.fun_sum hF).fderiv
  have hV (v : ℂ) :
      fderiv ℝ (fun ζ : ℂ ↦ σ (e.symm ζ)) z v / w =
        ∑ i ∈ s, fderiv ℝ (U i) z v / w := by
    rw [hD, _root_.sum_apply, Finset.sum_div]
  constructor
  · simpa only [weakComponent, strongChartX, realChartDerivative, planePoint, Complex.eta,
      j, e, z, w, U] using hV 1
  · simpa only [weakComponent, strongChartY, realChartDerivative, planePoint, Complex.eta,
      j, e, z, w, U] using hV Complex.I

private theorem strong_partition_components_sum_zero
    (X : ProperPointedMeasured) (G : ConformalRealization X) (s : Finset ℕ)
    (ρ : ℕ → X → ℝ) (hρ : ∀ i ∈ s, IsSmoothRealFunction X G (ρ i))
    (hOne : ∀ p, ∑ i ∈ s, ρ i p = 1) (p : X) :
    (∑ i ∈ s, weakComponent X G (strongChartX X G (ρ i)) p) = 0 ∧
    (∑ i ∈ s, weakComponent X G (strongChartY X G (ρ i)) p) = 0 := by
  have h := strong_components_finsetSum X G s ρ hρ p
  change weakComponent X G (strongChartX X G (fun p ↦ ∑ i ∈ s, ρ i p)) p = _ ∧
    weakComponent X G (strongChartY X G (fun p ↦ ∑ i ∈ s, ρ i p)) p = _ at h
  rw [show (fun p ↦ ∑ i ∈ s, ρ i p) = fun _ : X ↦ (1 : ℝ) from funext hOne] at h
  simp only [weakComponent, strongChartX, strongChartY, realChartDerivative,
    fderiv_const_apply, zero_apply, zero_div] at h
  exact ⟨h.1.symm, h.2.symm⟩

private theorem finite_patch_approximation
    {M : Type*} [MeasurableSpace M] {μ : Measure M} (s : Finset ℕ)
    {g F : M → ℝ} (hg : MemLp g 2 μ) (r : ℕ → M → ℝ)
    (hr : ∀ i ∈ s, MemLp (r i) 2 μ) {ε : ℝ} (hε : 0 < ε)
    (hErr : ∀ i ∈ s, (∫ p, (r i p)^2 ∂μ) < ε / ((s.card : ℝ) + 1)^2)
    (hSum : ∀ p, F p - g p = ∑ i ∈ s, r i p) :
    MemLp F 2 μ ∧ (∫ p, (F p - g p)^2 ∂μ) < ε := by
  let N := (s.card : ℝ)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  let δ := ε / (N + 1)^2
  have hMem : MemLp (fun p ↦ ∑ i ∈ s, r i p) 2 μ := memLp_finsetSum s hr
  refine ⟨?_, ?_⟩
  · have hEq : F = fun p ↦ (∑ i ∈ s, r i p) + g p := by
      funext p
      rw [← hSum p, sub_add_cancel]
    rw [hEq]
    exact hMem.add hg
  · have hSumLe : (∑ i ∈ s, ∫ p, (r i p)^2 ∂μ) ≤ N * δ := by
      calc
        _ ≤ ∑ _ ∈ s, δ := Finset.sum_le_sum (fun i hi ↦ (hErr i hi).le)
        _ = _ := by simp [N, nsmul_eq_mul]
    have hlt : N * (N * δ) < ε := by
      have hp : 0 < (N + 1)^2 := sq_pos_of_pos (by linarith)
      change N * (N * (ε / (N + 1)^2)) < ε
      rw [← mul_div_assoc, ← mul_div_assoc]
      apply (div_lt_iff₀ hp).mpr
      nlinarith [mul_pos hε (show 0 < 2 * N + 1 by linarith)]
    simp_rw [hSum]
    exact (integral_sq_finset_sum_error_le s r hr).trans_lt
      ((mul_le_mul_of_nonneg_left hSumLe hN).trans_lt hlt)

/-- One continuous, chartwise smooth function approximates the function and
both prescribed normalized gradient components on the same measured carrier. -/
theorem exists_compact_normal_uniform_sq_approximation
    (X : ProperPointedMeasured) [CompactSpace X] (G : ConformalRealization X)
    (f : X → ℝ) (dx dy : ℕ → Plane → ℝ) (h : HasWeakH1Gradient X G f dx dy)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ Φ : C(X, ℝ), IsSmoothRealFunction X G Φ ∧ MemLp Φ 2 X.measure ∧
      let gx := weakComponent X G (strongChartX X G Φ)
      let gy := weakComponent X G (strongChartY X G Φ)
      MemLp gx 2 X.measure ∧ MemLp gy 2 X.measure ∧
      (∫ p, (Φ p - f p)^2 ∂X.measure) < ε ∧
      (∫ p, (gx p - weakComponent X G dx p)^2 ∂X.measure) < ε ∧
      (∫ p, (gy p - weakComponent X G dy p)^2 ∂X.measure) < ε := by
  let _ := G.charts
  let _ := G.analytic
  obtain ⟨s, ρ, hρU, _, hOne⟩ := exists_finite_real_smooth_chart_partition
    (fun i ↦ (G.atlas.chart i).source) (fun i ↦ (G.atlas.chart i).open_source)
    (fun p ↦ ⟨chartIndex G.atlas p, chartIndex_mem G.atlas p⟩)
  let δ := ε / ((s.card : ℝ) + 1)^2
  have hδ : 0 < δ := div_pos hε (sq_pos_of_pos (by positivity))
  have hρC (i : ℕ) : HasCompactSupport (ρ i : X → ℝ) :=
    IsClosed.isCompact (isClosed_tsupport _)
  choose Φ hΦ hm hx hy hmErr hxErr hyErr using fun i ↦
    exists_global_normal_patch_approximation X G f dx dy h i (ρ i)
      (ρ i).contMDiff (hρC i) (hρU i) δ hδ
  -- The finite sum uses the same local mollifier for both derivatives in each patch.
  let u : X → ℝ := fun p ↦ ∑ i ∈ s, Φ i p
  have hρS (i : ℕ) (_ : i ∈ s) : IsSmoothRealFunction X G (ρ i) :=
    smooth_real_function_of_contMDiff X G (ρ i).contMDiff
  have hu : IsSmoothRealFunction X G u := smooth_real_finsetSum X G s
    (fun i ↦ Φ i) (fun i _ ↦ hΦ i)
  let gx := weakComponent X G (strongChartX X G u)
  let gy := weakComponent X G (strongChartY X G u)
  have hmEq (p : X) : u p - f p = ∑ i ∈ s, (Φ i p - ρ i p * f p) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hOne, one_mul]
  have hxEq (p : X) : gx p - weakComponent X G dx p =
      ∑ i ∈ s, firstPatchResidualComponent X G f dx (Φ i) (ρ i) (strongChartX X G) p := by
    have hS := (strong_components_finsetSum X G s (fun i ↦ Φ i) (fun i _ ↦ hΦ i) p).1
    have hρ0 := (strong_partition_components_sum_zero X G s (fun i ↦ ρ i) hρS hOne p).1
    change gx p = _ at hS
    simp only [firstPatchResidualComponent, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, hOne p, hρ0, one_mul, mul_zero, sub_zero, hS]
  have hyEq (p : X) : gy p - weakComponent X G dy p =
      ∑ i ∈ s, firstPatchResidualComponent X G f dy (Φ i) (ρ i) (strongChartY X G) p := by
    have hS := (strong_components_finsetSum X G s (fun i ↦ Φ i) (fun i _ ↦ hΦ i) p).2
    have hρ0 := (strong_partition_components_sum_zero X G s (fun i ↦ ρ i) hρS hOne p).2
    change gy p = _ at hS
    simp only [firstPatchResidualComponent, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, hOne p, hρ0, one_mul, mul_zero, sub_zero, hS]
  have ⟨hmL, hmB⟩ := finite_patch_approximation s h.1 _ (fun i _ ↦ hm i) hε
    (fun i _ ↦ hmErr i) hmEq
  have ⟨hxL, hxB⟩ := finite_patch_approximation s h.2.1 _ (fun i _ ↦ hx i) hε
    (fun i _ ↦ hxErr i) hxEq
  have ⟨hyL, hyB⟩ := finite_patch_approximation s h.2.2.1 _ (fun i _ ↦ hy i) hε
    (fun i _ ↦ hyErr i) hyEq
  exact ⟨⟨u, hu.1⟩, hu, hmL, hxL, hyL, hmB, hxB, hyB⟩

end WP.V5.Spectral.NormalWeakH1

end
