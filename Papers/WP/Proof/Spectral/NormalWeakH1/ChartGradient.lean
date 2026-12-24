import Papers.WP.Proof.Spectral.NormalWeakH1.ChartMeasure
import Papers.WP.Proof.Spectral.NormalWeakH1.FiniteAtlas
import Papers.WP.Proof.Geometry.ActualFermiNeumann.ApprovedWeakCoordinateChange
import Papers.WP.Proof.Geometry.ActualWeakGradient.WeakGradientUnique
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Distribution.Distribution
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-! The original distributional and strong gradients on real product coordinates. -/

noncomputable section

section

set_option autoImplicit false
open Set Function
open scoped ContDiff Manifold

namespace WP.V5.Spectral.NormalWeakH1

local notation "Plane" => ℝ × ℝ
local notation "E" => Complex.equivRealProdCLM

def realPlaneConformalChange (T : OpenPartialHomeomorph ℂ ℂ) :
    OpenPartialHomeomorph Plane Plane :=
  (E).symm.toHomeomorph.transOpenPartialHomeomorph (T.transHomeomorph (E).toHomeomorph)

theorem realPlaneConformalChange_source (T : OpenPartialHomeomorph ℂ ℂ) :
    (realPlaneConformalChange T).source = (E).symm ⁻¹' T.source := rfl

theorem realPlaneConformalChange_target (T : OpenPartialHomeomorph ℂ ℂ) :
    (realPlaneConformalChange T).target = (E).symm ⁻¹' T.target := rfl

theorem realPlaneConformalChange_apply (T : OpenPartialHomeomorph ℂ ℂ) (p : Plane) :
    realPlaneConformalChange T p = E (T ((E).symm p)) := rfl

theorem realPlaneConformalChange_symm (T : OpenPartialHomeomorph ℂ ℂ) :
    (realPlaneConformalChange T).symm = realPlaneConformalChange T.symm := by
  apply OpenPartialHomeomorph.ext <;> intros <;> rfl

theorem realPlaneConformalChange_contDiffOn (T : OpenPartialHomeomorph ℂ ℂ)
    (h : ContDiffOn ℝ ∞ T T.source) :
    ContDiffOn ℝ ∞ (realPlaneConformalChange T) (realPlaneConformalChange T).source := by
  change ContDiffOn ℝ ∞ (E ∘ T ∘ (E).symm) ((E).symm ⁻¹' T.source)
  exact (E).toContinuousLinearMap.contDiff.comp_contDiffOn
    (h.comp (E).symm.toContinuousLinearMap.contDiff.contDiffOn fun _ hx ↦ hx)

theorem realPlaneConformalChange_fderiv_apply (T : OpenPartialHomeomorph ℂ ℂ)
    {p : Plane} (h : DifferentiableAt ℂ T ((E).symm p)) (v : Plane) :
    fderiv ℝ (realPlaneConformalChange T) p v =
      E (deriv T ((E).symm p) * (E).symm v) := by
  change fderiv ℝ (E ∘ T ∘ (E).symm) p v = _
  have hT := h.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have hAll := (E).toContinuousLinearMap.hasFDerivAt.comp p
    (hT.comp p (E).symm.toContinuousLinearMap.hasFDerivAt)
  calc
    _ = E ((E).symm v * deriv T ((E).symm p)) :=
      congrArg (fun d : Plane →L[ℝ] Plane ↦ d v) hAll.fderiv
    _ = _ := by rw [mul_comm]

/-- The original product coordinate directions produce the same exact
conformal cotangent scale as the real area Jacobian. -/
theorem normalized_realPlaneConformalChange_energy
    (T : OpenPartialHomeomorph ℂ ℂ) {p : Plane}
    (h : DifferentiableAt ℂ T ((E).symm p)) (u v w w' : ℝ)
    (hw : 0 < w) (hw' : 0 < w')
    (hWeight : w = w' * ‖deriv T ((E).symm p)‖ ^ 2) :
    let d₁ := fderiv ℝ (realPlaneConformalChange T) p (1, 0)
    let d₂ := fderiv ℝ (realPlaneConformalChange T) p (0, 1)
    ((d₁.1 * u + d₁.2 * v) / Real.sqrt w)^2 +
      ((d₂.1 * u + d₂.2 * v) / Real.sqrt w)^2 = (u^2 + v^2) / w' := by
  dsimp only
  rw [realPlaneConformalChange_fderiv_apply T h (1, 0),
    realPlaneConformalChange_fderiv_apply T h (0, 1)]
  have hOne : (E).symm ((1, 0) : Plane) = 1 := rfl
  have hI : (E).symm ((0, 1) : Plane) = Complex.I := rfl
  rw [hOne, hI, mul_one]
  let a := deriv T ((E).symm p)
  change ((a.re * u + a.im * v) / Real.sqrt w)^2 +
    (((a * Complex.I).re * u + (a * Complex.I).im * v) / Real.sqrt w)^2 = _
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
    zero_sub, add_zero, div_pow, Real.sq_sqrt hw.le]
  rw [← add_div]
  have hSum : (a.re * u + a.im * v)^2 + (-a.im * u + a.re * v)^2 =
      ‖a‖^2 * (u^2 + v^2) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [hSum]
  have ha : ‖a‖ ^ 2 ≠ 0 := by
    intro hz
    have hw0 : w = 0 := by simpa only [a, hz, mul_zero] using hWeight
    exact hw.ne' hw0
  rw [hWeight]
  change ‖a‖^2 * (u^2 + v^2) / (w' * ‖a‖^2) = (u^2 + v^2) / w'
  have ha₀ : ‖a‖ ≠ 0 := fun ha₀ ↦ ha (by rw [ha₀]; norm_num)
  field_simp [hw'.ne', ha, ha₀]

end WP.V5.Spectral.NormalWeakH1

end

section

open MeasureTheory Set

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets

private lemma weakGradientOn_function_congr {Omega : Set Plane} {f g gx gy : Plane → ℂ}
    (h : WeakGradientOn Omega f gx gy) (he : f =ᵐ[volume.restrict Omega] g) :
    WeakGradientOn Omega g gx gy := by
  refine ⟨LocallyIntegrableOn.congr he h.1,h.2.1,h.2.2.1,?_⟩
  intro phi hphi hc hs
  have hx : (∫p in Omega,g p*(testX phi p:ℂ)) = ∫p in Omega,f p*(testX phi p:ℂ) := by
    apply integral_congr_ae
    filter_upwards [he] with p hp
    rw [hp]
  have hy : (∫p in Omega,g p*(testY phi p:ℂ)) = ∫p in Omega,f p*(testY phi p:ℂ) := by
    apply integral_congr_ae
    filter_upwards [he] with p hp
    rw [hp]
  rw [hx,hy]
  exact h.2.2.2 phi hphi hc hs

end WP.V5.Stage1.FermiCollar

end

section

set_option autoImplicit false
open Set MeasureTheory
open scoped ContDiff Topology

namespace WP.V5.Spectral.NormalWeakH1

open WP.V5.Stage1.FermiCollar
open WP.V5.Stage1.FermiCollar.ClassicalTargets

/-- The weak coordinate components in two charts agree a.e. by the actual
inverse-coordinate derivative. Both witnesses use the original weak tests. -/
theorem ae_real_weak_components_across_change
    (e : OpenPartialHomeomorph Plane Plane)
    (he : ContDiffOn ℝ 1 e e.source) (he' : ContDiffOn ℝ 1 e.symm e.target)
    {f gx gy f' gx' gy' : Plane → ℝ}
    (hf : WeakGradientOn e.source (fun p ↦ (f p : ℂ))
      (fun p ↦ (gx p : ℂ)) (fun p ↦ (gy p : ℂ)))
    (hf' : WeakGradientOn e.target (fun p ↦ (f' p : ℂ))
      (fun p ↦ (gx' p : ℂ)) (fun p ↦ (gy' p : ℂ)))
    (hEq : EqOn (f ∘ e.symm) f' e.target) :
    ∀ᵐ p ∂volume.restrict e.target,
      let da := fderiv ℝ e.symm p (1, 0)
      let db := fderiv ℝ e.symm p (0, 1)
      gx' p = da.1 * gx (e.symm p) + da.2 * gy (e.symm p) ∧
      gy' p = db.1 * gx (e.symm p) + db.2 * gy (e.symm p) := by
  have hNew := ApprovedClassical.weak_coordinate_change e.source e.target
    e.open_source e.open_target e e.symm he he' (fun _ hp ↦ e.map_source hp) (fun _ hp ↦ e.map_target hp)
    (fun _ hp ↦ e.left_inv hp) (fun _ hp ↦ e.right_inv hp) _ _ _ hf
  have hAe : (fun p ↦ (f (e.symm p) : ℂ)) =ᵐ[volume.restrict e.target]
      (fun p ↦ (f' p : ℂ)) :=
    (ae_restrict_mem e.open_target.measurableSet).mono fun p hp ↦ congrArg Complex.ofReal (hEq hp)
  have ⟨hx, hy⟩ := weakGradientOn_unique e.open_target hf'
    (weakGradientOn_function_congr hNew hAe)
  filter_upwards [hx, hy] with p hxp hyp
  constructor
  · apply Complex.ofReal_injective
    simpa only [Complex.ofReal_add, Complex.ofReal_mul, Complex.real_smul] using hxp
  · apply Complex.ofReal_injective
    simpa only [Complex.ofReal_add, Complex.ofReal_mul, Complex.real_smul] using hyp

end WP.V5.Spectral.NormalWeakH1

end

section

set_option autoImplicit false
open Function MeasureTheory Set
open scoped ContDiff ENNReal Manifold

namespace WP.V5.Spectral.NormalWeakH1

open WP.V5.MeasuredGeometry WP.V5.Geometry.ConformalNormal
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets

/-- The actual two chart coordinate changes in the product plane used by
the original weak tests. -/
def normalPlaneTransition (X : ProperPointedMeasured) (G : ConformalRealization X)
    (i j : ℕ) : OpenPartialHomeomorph Plane Plane := by
  let _ := G.charts
  exact realPlaneConformalChange ((G.atlas.chart i).symm.trans (G.atlas.chart j))

theorem normalPlaneTransition_source_subset
    (X : ProperPointedMeasured) (G : ConformalRealization X) (i j : ℕ) :
    (normalPlaneTransition X G i j).source ⊆ coordinateDomain X G i := by
  let _ := G.charts
  intro p hp
  change Complex.equivRealProdCLM.symm p ∈ ((G.atlas.chart i).symm.trans (G.atlas.chart j)).source
    at hp
  rw [OpenPartialHomeomorph.trans_source] at hp
  exact hp.1

theorem normalPlaneTransition_symm
    (X : ProperPointedMeasured) (G : ConformalRealization X) (i j : ℕ) :
    (normalPlaneTransition X G i j).symm = normalPlaneTransition X G j i := by
  let _ := G.charts
  rw [normalPlaneTransition, normalPlaneTransition, realPlaneConformalChange_symm,
    OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm]

theorem normalPlaneTransition_contDiffOn
    (X : ProperPointedMeasured) (G : ConformalRealization X) (i j : ℕ) :
    ContDiffOn ℝ ∞ (normalPlaneTransition X G i j) (normalPlaneTransition X G i j).source := by
  let _ := G.charts
  let _ := G.analytic
  exact realPlaneConformalChange_contDiffOn _
    (real_smooth_atlas_transition (G.atlas.mem_atlas i) (G.atlas.mem_atlas j))

theorem normalPlaneTransition_coordinateFunction
    (X : ProperPointedMeasured) (G : ConformalRealization X) (i j : ℕ) (f : X → ℝ) :
    EqOn (coordinateFunction X G f i ∘ (normalPlaneTransition X G i j).symm)
      (coordinateFunction X G f j) (normalPlaneTransition X G i j).target := by
  let _ := G.charts
  let iChart := G.atlas.chart i
  let jChart := G.atlas.chart j
  let L := Complex.equivRealProdCLM
  intro p hp
  have hp' : L.symm p ∈ (jChart.symm.trans iChart).source := by
    change p ∈ (normalPlaneTransition X G i j).symm.source at hp
    rw [normalPlaneTransition_symm] at hp
    exact hp
  have h : jChart.symm (L.symm p) ∈ iChart.source := by
    rw [OpenPartialHomeomorph.trans_source] at hp'
    exact hp'.2
  rw [normalPlaneTransition_symm]
  change f (iChart.symm (L.symm (L (iChart (jChart.symm (L.symm p)))))) =
    f (jChart.symm (L.symm p))
  rw [ContinuousLinearEquiv.symm_apply_apply, iChart.left_inv h]

/-- The normalization uses the actual chart inverse and the supplied weak
derivative representatives on their original overlapping test domains. -/
theorem ae_normal_weak_components_overlap
    (X : ProperPointedMeasured) (G : ConformalRealization X)
    (f : X → ℝ) (dx dy : ℕ → Plane → ℝ)
    (h : HasWeakH1Gradient X G f dx dy) (i j : ℕ) :
    let e := normalPlaneTransition X G i j
    ∀ᵐ p ∂volume.restrict e.target,
      let a := fderiv ℝ e.symm p (1, 0)
      let b := fderiv ℝ e.symm p (0, 1)
      dx j p = a.1 * dx i (e.symm p) + a.2 * dy i (e.symm p) ∧
      dy j p = b.1 * dx i (e.symm p) + b.2 * dy i (e.symm p) := by
  intro e
  have hSrc := normalPlaneTransition_source_subset X G i j
  have hTgt : e.target ⊆ coordinateDomain X G j := by
    change e.symm.source ⊆ _
    rw [show e = normalPlaneTransition X G i j from rfl, normalPlaneTransition_symm]
    exact normalPlaneTransition_source_subset X G j i
  have hD : ContDiffOn ℝ 1 e e.source :=
    (normalPlaneTransition_contDiffOn X G i j).of_le (by simp)
  have hD' : ContDiffOn ℝ 1 e.symm e.target := by
    change ContDiffOn ℝ 1 e.symm e.symm.source
    rw [show e = normalPlaneTransition X G i j from rfl, normalPlaneTransition_symm]
    exact (normalPlaneTransition_contDiffOn X G j i).of_le (by simp)
  exact ae_real_weak_components_across_change e hD hD'
    (weakGradientOn_mono hSrc (h.2.2.2 i).2.2.2)
    (weakGradientOn_mono hTgt (h.2.2.2 j).2.2.2)
    (normalPlaneTransition_coordinateFunction X G i j f)

end WP.V5.Spectral.NormalWeakH1

end

section

set_option autoImplicit false
open Function Set Filter
open scoped ContDiff Topology

namespace WP.V5.Spectral.NormalWeakH1

open WP.V5.MeasuredGeometry WP.V5.Geometry.ConformalNormal WP.V5.Spectral.NetLowCount
open WP.V5.Stage1.FermiCollar.ClassicalTargets

theorem coordinateFunction_contDiffOn
    (X : ProperPointedMeasured) (G : ConformalRealization X) {F : X → ℝ}
    (hF : IsSmoothRealFunction X G F) (i : ℕ) :
    ContDiffOn ℝ ∞ (coordinateFunction X G F i) (coordinateDomain X G i) := by
  let _ := G.charts
  change ContDiffOn ℝ ∞ ((fun z : ℂ ↦ F ((G.atlas.chart i).symm z)) ∘
    Complex.equivRealProdCLM.symm) (Complex.equivRealProdCLM.symm ⁻¹' (G.atlas.chart i).target)
  exact (hF.2 i).comp Complex.equivRealProdCLM.symm.contDiff.contDiffOn fun _ hp ↦ hp

private theorem coordinateFunction_fderiv_apply
    (X : ProperPointedMeasured) (G : ConformalRealization X) {F : X → ℝ}
    (hF : IsSmoothRealFunction X G F) (i : ℕ) {p : Plane}
    (hp : p ∈ coordinateDomain X G i) (v : Plane) :
    fderiv ℝ (coordinateFunction X G F i) p v =
      realChartDerivative X G F i (planePoint p) (Complex.equivRealProdCLM.symm v) := by
  let _ := G.charts
  let g : ℂ → ℝ := fun z ↦ F ((G.atlas.chart i).symm z)
  let E := Complex.equivRealProdCLM
  have hmem : E.symm p ∈ (G.atlas.chart i).target := hp
  have hd := ((hF.2 i).differentiableOn (by simp) _ hmem).differentiableAt
    ((G.atlas.chart i).open_target.mem_nhds hmem)
  have H := (hd.hasFDerivAt.comp p E.symm.toContinuousLinearMap.hasFDerivAt).fderiv
  change fderiv ℝ (g ∘ E.symm) p v = fderiv ℝ g (E.symm p) (E.symm v)
  exact congrArg (fun L : Plane →L[ℝ] ℝ ↦ L v) H

theorem strongChartX_eq_fderiv_coordinateFunction
    (X : ProperPointedMeasured) (G : ConformalRealization X) {F : X → ℝ}
    (hF : IsSmoothRealFunction X G F) (i : ℕ) {p : Plane}
    (hp : p ∈ coordinateDomain X G i) :
    strongChartX X G F i p = fderiv ℝ (coordinateFunction X G F i) p (1, 0) :=
  (coordinateFunction_fderiv_apply X G hF i hp (1, 0)).symm

theorem strongChartY_eq_fderiv_coordinateFunction
    (X : ProperPointedMeasured) (G : ConformalRealization X) {F : X → ℝ}
    (hF : IsSmoothRealFunction X G F) (i : ℕ) {p : Plane}
    (hp : p ∈ coordinateDomain X G i) :
    strongChartY X G F i p = fderiv ℝ (coordinateFunction X G F i) p (0, 1) :=
  (coordinateFunction_fderiv_apply X G hF i hp (0, 1)).symm

/-- The derivative of the same smooth function transforms by the exact
inverse-coordinate derivative on every point of the overlap. -/
theorem strong_normal_coordinates_overlap
    (X : ProperPointedMeasured) (G : ConformalRealization X) {F : X → ℝ}
    (hF : IsSmoothRealFunction X G F) (i j : ℕ) :
    let e := normalPlaneTransition X G i j
    ∀ p ∈ e.target,
      let a := fderiv ℝ e.symm p (1, 0)
      let b := fderiv ℝ e.symm p (0, 1)
      strongChartX X G F j p =
        a.1 * strongChartX X G F i (e.symm p) + a.2 * strongChartY X G F i (e.symm p) ∧
      strongChartY X G F j p =
        b.1 * strongChartX X G F i (e.symm p) + b.2 * strongChartY X G F i (e.symm p) := by
  intro e p hp
  have hi : e.symm p ∈ coordinateDomain X G i :=
    normalPlaneTransition_source_subset X G i j (e.map_target hp)
  have hj : p ∈ coordinateDomain X G j := by
    apply normalPlaneTransition_source_subset X G j i
    rw [← normalPlaneTransition_symm]
    exact hp
  have he' : ContDiffOn ℝ ∞ e.symm e.target := by
    change ContDiffOn ℝ ∞ e.symm e.symm.source
    rw [show e = normalPlaneTransition X G i j from rfl, normalPlaneTransition_symm]
    exact normalPlaneTransition_contDiffOn X G j i
  let f := coordinateFunction X G F i
  let g := coordinateFunction X G F j
  have hf : DifferentiableAt ℝ f (e.symm p) :=
    ((coordinateFunction_contDiffOn X G hF i).differentiableOn (by simp) _ hi).differentiableAt
      ((coordinateDomain_open X G i).mem_nhds hi)
  have hsymm := (he'.differentiableOn (by simp) p hp).differentiableAt (e.open_target.mem_nhds hp)
  have hEq : f ∘ e.symm =ᶠ[𝓝 p] g := by
    filter_upwards [e.open_target.mem_nhds hp] with q hq
    exact normalPlaneTransition_coordinateFunction X G i j F hq
  have hD : fderiv ℝ g p = (fderiv ℝ f (e.symm p)).comp (fderiv ℝ e.symm p) :=
    hEq.fderiv_eq.symm.trans (hf.hasFDerivAt.comp p hsymm.hasFDerivAt).fderiv
  have hApply (v : Plane) :
      fderiv ℝ g p v = (fderiv ℝ e.symm p v).1 * fderiv ℝ f (e.symm p) (1, 0) +
        (fderiv ℝ e.symm p v).2 * fderiv ℝ f (e.symm p) (0, 1) := by
    rw [hD]
    let d := fderiv ℝ e.symm p v
    change fderiv ℝ f (e.symm p) d = _
    have hd : d = d.1 • ((1, 0) : Plane) + d.2 • ((0, 1) : Plane) := by
      ext <;> simp
    nth_rw 1 [hd]
    rw [map_add, map_smul, map_smul]
    rfl
  dsimp only
  rw [strongChartX_eq_fderiv_coordinateFunction X G hF j hj,
    strongChartY_eq_fderiv_coordinateFunction X G hF j hj,
    strongChartX_eq_fderiv_coordinateFunction X G hF i hi,
    strongChartY_eq_fderiv_coordinateFunction X G hF i hi]
  exact ⟨hApply (1, 0), hApply (0, 1)⟩

end WP.V5.Spectral.NormalWeakH1

end

section

set_option autoImplicit false
open Function MeasureTheory Set
open scoped ContDiff ENNReal Manifold

namespace WP.V5.Spectral.NormalWeakH1

open WP.V5.MeasuredGeometry WP.V5.Geometry.ConformalNormal
open WP.V5.Stage1.FermiCollar.ClassicalTargets

def normalPointCoordinate (X : ProperPointedMeasured) (G : ConformalRealization X)
    (i : ℕ) (p : X) : Plane := by
  let _ := G.charts
  exact Complex.equivRealProdCLM ((G.atlas.chart i) p)

theorem normalPointCoordinate_in_overlap
    (X : ProperPointedMeasured) (G : ConformalRealization X) (i j : ℕ) (x : X) :
    letI := G.charts
    x ∈ (G.atlas.chart i).source → x ∈ (G.atlas.chart j).source →
    normalPointCoordinate X G j x ∈ (normalPlaneTransition X G i j).target := by
  let _ := G.charts
  intro hi hj
  change normalPointCoordinate X G j x ∈ (normalPlaneTransition X G i j).symm.source
  rw [normalPlaneTransition_symm]
  change Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM ((G.atlas.chart j) x)) ∈
    ((G.atlas.chart j).symm.trans (G.atlas.chart i)).source
  rw [ContinuousLinearEquiv.symm_apply_apply, OpenPartialHomeomorph.trans_source]
  refine ⟨(G.atlas.chart j).map_source hj, ?_⟩
  change (G.atlas.chart j).symm ((G.atlas.chart j) x) ∈ (G.atlas.chart i).source
  rwa [(G.atlas.chart j).left_inv hj]

theorem normalPointCoordinate_inverse_change
    (X : ProperPointedMeasured) (G : ConformalRealization X) (i j : ℕ) (x : X) :
    letI := G.charts
    x ∈ (G.atlas.chart j).source →
      (normalPlaneTransition X G i j).symm (normalPointCoordinate X G j x) =
        normalPointCoordinate X G i x := by
  let _ := G.charts
  intro hj
  rw [normalPlaneTransition_symm]
  let E := Complex.equivRealProdCLM
  change E ((G.atlas.chart i) ((G.atlas.chart j).symm (E.symm (E ((G.atlas.chart j) x))))) =
    E ((G.atlas.chart i) x)
  rw [ContinuousLinearEquiv.symm_apply_apply, (G.atlas.chart j).left_inv hj]

theorem ae_normal_weak_components_on_carrier
    (X : ProperPointedMeasured) (G : ConformalRealization X)
    (f : X → ℝ) (dx dy : ℕ → Plane → ℝ)
    (h : HasWeakH1Gradient X G f dx dy) (i j : ℕ) :
    letI := G.charts
    ∀ᵐ x ∂X.measure.restrict (G.atlas.chart j).source,
      x ∈ (G.atlas.chart i).source →
      let q := normalPointCoordinate X G j x
      let q' := normalPointCoordinate X G i x
      let e := normalPlaneTransition X G i j
      let a := fderiv ℝ e.symm q (1, 0)
      let b := fderiv ℝ e.symm q (0, 1)
      dx j q = a.1 * dx i q' + a.2 * dy i q' ∧
      dy j q = b.1 * dx i q' + b.2 * dy i q' := by
  let _ := G.charts
  let _ := G.analytic
  let P : X → Prop := fun x ↦
    x ∈ (G.atlas.chart i).source →
      let q := normalPointCoordinate X G j x
      let q' := normalPointCoordinate X G i x
      let e := normalPlaneTransition X G i j
      let a := fderiv ℝ e.symm q (1, 0)
      let b := fderiv ℝ e.symm q (0, 1)
      dx j q = a.1 * dx i q' + a.2 * dy i q' ∧
      dy j q = b.1 * dx i q' + b.2 * dy i q'
  change ∀ᵐ x ∂X.measure.restrict (G.atlas.chart j).source, P x
  rw [G.area_eq]
  apply (normal_area_chart_ae_iff G.atlas G.weight j P).2
  let e := normalPlaneTransition X G i j
  let R : Plane → Prop := fun p ↦
    let a := fderiv ℝ e.symm p (1, 0)
    let b := fderiv ℝ e.symm p (0, 1)
    dx j p = a.1 * dx i (e.symm p) + a.2 * dy i (e.symm p) ∧
    dy j p = b.1 * dx i (e.symm p) + b.2 * dy i (e.symm p)
  have hR : ∀ᵐ p ∂(volume : Measure Plane), p ∈ e.target → R p :=
    (ae_restrict_iff' e.open_target.measurableSet).1
      (ae_normal_weak_components_overlap X G f dx dy h i j)
  have hC : ∀ᵐ z ∂(volume : Measure ℂ),
      Complex.equivRealProdCLM z ∈ e.target → R (Complex.equivRealProdCLM z) := by
    have hM := Complex.volume_preserving_equiv_real_prod
    have hMap : ∀ᵐ p ∂Measure.map Complex.measurableEquivRealProd (volume : Measure ℂ),
        p ∈ e.target → R p := by rwa [hM.map_eq]
    simpa only [Complex.measurableEquivRealProd_apply, Complex.equivRealProdCLM_apply] using
      ae_of_ae_map hM.measurable.aemeasurable hMap
  have hAbs : (coordinateArea G.weight j).restrict (G.atlas.chart j).target ≪
      (volume : Measure ℂ) :=
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).trans
      (withDensity_absolutelyContinuous _ _)
  filter_upwards [hC.filter_mono hAbs.ae_le,
    ae_restrict_mem (G.atlas.chart j).open_target.measurableSet] with z hRz hz
  let x := (G.atlas.chart j).symm z
  have hj : x ∈ (G.atlas.chart j).source := (G.atlas.chart j).map_target hz
  intro hi
  have hQ : normalPointCoordinate X G j x = Complex.equivRealProdCLM z := by
    change Complex.equivRealProdCLM ((G.atlas.chart j) ((G.atlas.chart j).symm z)) = _
    rw [(G.atlas.chart j).right_inv hz]
  have hOverlap := normalPointCoordinate_in_overlap X G i j x hi hj
  have h := hRz (hQ ▸ hOverlap)
  rw [← hQ] at h
  simpa only [R, e, normalPointCoordinate_inverse_change X G i j x hj] using h

end WP.V5.Spectral.NormalWeakH1

end

section

set_option autoImplicit false
open Function MeasureTheory Set
open scoped ContDiff Manifold Topology

namespace WP.V5.Spectral.NormalWeakH1

open WP.V5.MeasuredGeometry WP.V5.Geometry.ConformalNormal WP.V5.Spectral.NetLowCount
open WP.V5.Stage1.FermiCollar.ClassicalTargets

private theorem chartIndex_eq_of_mem_firstCell
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] (A : CountableAtlas M)
    {i : ℕ} {p : M} (hp : p ∈ chartCell A i) : chartIndex A p = i := by
  by_contra h
  exact Set.disjoint_left.mp (chartCell_pairwiseDisjoint A h) (point_mem_first_cell A p) hp

/-- Any chartwise continuous family has a measurable literal normalized first-chart component. -/
theorem measurable_normalComponent_of_continuousOn
    (X : ProperPointedMeasured) (G : ConformalRealization X) (d : ℕ → Plane → ℝ)
    (hd : ∀ i, ContinuousOn (d i) (coordinateDomain X G i)) :
    Measurable (weakComponent X G d) := by
  classical
  let _ := G.charts
  let A := G.atlas
  let raw (i : ℕ) (p : X) := d i (normalPointCoordinate X G i p) /
    Real.sqrt (G.weight.weight i ((A.chart i) p))
  let extend (i : ℕ) := (A.chart i).source.piecewise (raw i) (fun _ ↦ 0)
  have hCont (i : ℕ) : ContinuousOn (raw i) (A.chart i).source := by
    have hE : ContinuousOn (normalPointCoordinate X G i) (A.chart i).source :=
      Complex.equivRealProdCLM.continuous.comp_continuousOn (A.chart i).continuousOn
    have hMem : MapsTo (normalPointCoordinate X G i) (A.chart i).source
        (coordinateDomain X G i) := by
      intro p hp
      change Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM ((A.chart i) p)) ∈
        (A.chart i).target
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using (A.chart i).map_source hp
    exact ((hd i).comp hE hMem).div
      (((G.weight.continuous i).comp (A.chart i).continuousOn
        (fun _ hp ↦ (A.chart i).map_source hp)).sqrt)
      (fun p hp ↦ (Real.sqrt_pos.mpr (G.weight.positive i _ ((A.chart i).map_source hp))).ne')
  have hMeas (i : ℕ) : Measurable (extend i) :=
    (hCont i).measurable_piecewise continuousOn_const (A.chart i).open_source.measurableSet
  have hEq (i : ℕ) {p : X} (hp : p ∈ chartCell A i) :
      weakComponent X G d p = extend i p := by
    have hI := chartIndex_eq_of_mem_firstCell A hp
    dsimp [weakComponent, pointWeight, extend]
    rw [hI, Set.piecewise_eq_of_mem _ _ _ hp.1]
    rfl
  intro S hS
  have hPre : weakComponent X G d ⁻¹' S = ⋃ i, chartCell A i ∩ extend i ⁻¹' S := by
    ext p
    constructor
    · intro hp
      let i := chartIndex A p
      have hi := point_mem_first_cell A p
      refine mem_iUnion.mpr ⟨i, hi, ?_⟩
      change extend i p ∈ S
      rwa [← hEq i hi]
    · intro hp
      obtain ⟨i, hi, h⟩ := mem_iUnion.mp hp
      change weakComponent X G d p ∈ S
      rwa [hEq i hi]
  rw [hPre]
  exact MeasurableSet.iUnion fun i ↦ (chartCell_measurable A i).inter (hS.preimage (hMeas i))

theorem measurable_strong_normal_components
    (X : ProperPointedMeasured) (G : ConformalRealization X) {Φ : X → ℝ}
    (hΦ : IsSmoothRealFunction X G Φ) :
    Measurable (weakComponent X G (strongChartX X G Φ)) ∧
      Measurable (weakComponent X G (strongChartY X G Φ)) := by
  have hD (i : ℕ) (v : Plane) :
      ContinuousOn (fun p ↦ fderiv ℝ (coordinateFunction X G Φ i) p v)
        (coordinateDomain X G i) :=
    ((coordinateFunction_contDiffOn X G hΦ i).continuousOn_fderiv_of_isOpen
      (coordinateDomain_open X G i) (by simp)).clm_apply continuousOn_const
  exact ⟨measurable_normalComponent_of_continuousOn X G _ fun i ↦ (hD i (1, 0)).congr
      (fun _ hp ↦ strongChartX_eq_fderiv_coordinateFunction X G hΦ i hp),
    measurable_normalComponent_of_continuousOn X G _ fun i ↦ (hD i (0, 1)).congr
      (fun _ hp ↦ strongChartY_eq_fderiv_coordinateFunction X G hΦ i hp)⟩

end WP.V5.Spectral.NormalWeakH1

end
