import Papers.WP.Proof.Geometry.NormalVolumeInjectivity.OriginalRadialLiftLength
import Papers.WP.Proof.Geometry.NormalVolumeInjectivity.SharpOriginalExponential

/-! Path continuation through the true original exponential below its
conjugacy threshold. -/

noncomputable section
set_option autoImplicit false
open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

namespace WP.V5.Geometry.ConformalNormal.MetricConstruction

open WP.V5.Geometry.ConformalNormal.VolumeInjectivity

variable {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ, ℂ) ω M] {A : CountableAtlas M} (w : AtlasWeight M A)

/-- The invertible original derivative on the curvature-controlled region
is strict, so the same old exponential has a genuine local inverse germ. -/
theorem exists_original_exponential_strict_derivative_equiv
    (hw : SmoothWeight M w) (hComplete : GeodesicallyComplete w) {K : ℝ} (hK : 0 < K)
    (hCurv : ∀ p, |gaussianCurvature w p| ≤ K) (p : M) (x : ℂ)
    (hShort : Real.sqrt K * (Real.sqrt (pointWeight w p) * ‖x‖) < Real.pi) :
    let i := chartIndex A (exponential w p x)
    ∃ L : ℂ ≃L[ℝ] ℂ, HasStrictFDerivAt ((A.chart i) ∘ exponential w p) (L : ℂ →L[ℝ] ℂ) x := by
  intro i
  have hi : exponential w p x ∈ (A.chart i).source := chartIndex_mem A _
  have hS := (original_exponential_smooth_in_chart w hw p x i hi).2
  obtain ⟨L, hL⟩ := exists_original_exponential_derivative_equiv w hw hComplete hK hCurv p x hShort
  exact ⟨L, hS.hasStrictFDerivAt' hL (by simp)⟩

/-- Restrict the actual exponential to a physical ball below the original
conjugacy threshold as an actual local homeomorphism. -/
theorem original_exponential_on_tangentBall_isLocalHomeomorph
    (hw : SmoothWeight M w) (hComplete : GeodesicallyComplete w) {K R : ℝ}
    (hK : 0 < K) (hShort : Real.sqrt K * R < Real.pi)
    (hCurv : ∀ p, |gaussianCurvature w p| ≤ K) (p : M) :
    IsLocalHomeomorph (fun x : tangentBall w p R ↦ exponential w p x) := by
  let D : Set ℂ := tangentBall w p R
  have hDOpen : IsOpen D := (tangentBall w p R).isOpen
  have hRShort (x : D) : Real.sqrt K * (Real.sqrt (pointWeight w p) * ‖(x : ℂ)‖) < Real.pi := by
    have h := (mem_tangentBall_iff_physical_norm w p R x).mp x.2
    exact (mul_lt_mul_of_pos_left h (Real.sqrt_pos.mpr hK)).trans hShort
  exact isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr
    ((original_exponential_isLocalHomeomorphOn w hw hComplete hK hCurv p).comp
      hDOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn
      (fun y _ ↦ hRShort y))

/-- Lift an original path while its physical length plus the initial
physical velocity radius is strictly below the original conjugacy cutoff. -/
theorem exists_original_exponential_path_lift
    (hw : SmoothWeight M w) (hComplete : GeodesicallyComplete w) {K R : ℝ}
    (hK : 0 < K) (hR : 0 < R) (hShort : Real.sqrt K * R < Real.pi)
    (hCurv : ∀ p, |gaussianCurvature w p| ≤ K) (p : M)
    {γ : ℝ → M} (hγ : IsC1Curve A γ) {x : ℂ} (hx0 : exponential w p x = γ 0)
    (hBudget : Real.sqrt (pointWeight w p) * ‖x‖ +
      (∫ s in (0 : ℝ)..1, curveSpeed w γ s) < R) :
    ∃ β : ℝ → ℂ, ContinuousOn β (Icc 0 1) ∧ β 0 = x ∧
      EqOn ((exponential w p) ∘ β) γ (Icc 0 1) ∧
      MapsTo β (Icc 0 1) (tangentBall w p R) ∧
      ∀ t ∈ Icc 0 1, Real.sqrt (pointWeight w p) * ‖β t‖ ≤
        Real.sqrt (pointWeight w p) * ‖x‖ +
        ∫ s in (0 : ℝ)..t, curveSpeed w γ s := by
  let E := exponential w p
  let m := pointWeight w p
  let w₀ := Real.sqrt m
  let D : Set ℂ := tangentBall w p R
  let L (t : ℝ) := ∫ s in (0 : ℝ)..t, curveSpeed w γ s
  let B := w₀ * ‖x‖ + L 1
  have hW₀ : 0 < w₀ := Real.sqrt_pos.mpr (pointWeight_pos w p)
  have hSpeed := continuous_curveSpeed w hγ
  have hSpeed0 (s : ℝ) : 0 ≤ curveSpeed w γ s := by
    unfold curveSpeed coordinateSpeed
    positivity
  have hL0 : 0 ≤ L 1 := intervalIntegral.integral_nonneg zero_le_one (fun s _ ↦ hSpeed0 s)
  have hLmono (t : ℝ) (ht : t ∈ Icc 0 1) : L t ≤ L 1 :=
    intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (ae_of_all _ hSpeed0) (hSpeed.intervalIntegrable _ _)
  have hDx : x ∈ D := (mem_tangentBall_iff_physical_norm w p R x).mpr
    ((le_add_of_nonneg_right hL0).trans_lt hBudget)
  let P : D → M := E ∘ Subtype.val
  have hRShort (x : ℂ) (hx : x ∈ D) : Real.sqrt K * (w₀ * ‖x‖) < Real.pi := by
    have h := (mem_tangentBall_iff_physical_norm w p R x).mp hx
    exact (mul_lt_mul_of_pos_left h (Real.sqrt_pos.mpr hK)).trans hShort
  have hP : IsLocalHomeomorph P :=
    original_exponential_on_tangentBall_isLocalHomeomorph w hw hComplete hK hShort hCurv p
  let C := closedBall (0 : ℂ) (B / w₀)
  let Kc : Set D := Subtype.val ⁻¹' C
  have hCD : C ⊆ D := closedBall_subset_ball (div_lt_div_of_pos_right hBudget hW₀)
  have hKc : IsCompact Kc := by
    change IsCompact ((Subtype.val : D → ℂ) ⁻¹' C)
    rw [IsEmbedding.subtypeVal.isCompact_iff, image_preimage_eq_inter_range, Subtype.range_coe_subtype,
]
    change IsCompact (C ∩ D)
    rw [inter_eq_left.mpr hCD]
    exact isCompact_closedBall _ _
  have hxK : (⟨x, hDx⟩ : D) ∈ Kc := by
    change x ∈ C
    rw [show C = closedBall (0 : ℂ) (B / w₀) from rfl, mem_closedBall, dist_zero_right,
      le_div_iff₀ hW₀, mul_comm ‖x‖]
    exact le_add_of_nonneg_right hL0
  have hDstrict (y : ℂ) (hy : y ∈ D) :
      let i := chartIndex A (E y)
      ∃ L : ℂ ≃L[ℝ] ℂ, HasStrictFDerivAt ((A.chart i) ∘ E) (L : ℂ →L[ℝ] ℂ) y :=
    exists_original_exponential_strict_derivative_equiv w hw hComplete hK hCurv p y (hRShort y hy)
  have hGauss (i : ℕ) (y : ℂ) (hy : y ∈ D) (hi : E y ∈ (A.chart i).source) :
      let F := (A.chart i) ∘ E
      let L := fderiv ℝ F y
      ∀ a : ℂ, w.weight i (F y) * ⟪L y, L a⟫_ℝ = m * ⟪y, a⟫_ℝ := by
    intro F L a
    exact original_exponential_gauss_lemma_of_smooth_radius w hComplete hw
      (original_smoothExponentialRadius w hw p hR) i a hy hi
  have hBound (t : ℝ) (ht : t ∈ Icc 0 1) (β : ℝ → D) (hβ : ContinuousOn β (Icc 0 t))
      (hβ0 : β 0 = ⟨x, hDx⟩) (hEq : EqOn (P ∘ β) γ (Icc 0 t)) (u : ℝ) (hu : u ∈ Icc 0 t) :
      β u ∈ Kc := by
    let b : ℝ → ℂ := Subtype.val ∘ β
    have hSub : Icc 0 u ⊆ Icc 0 t := Icc_subset_Icc_right hu.2
    have hbC : ContinuousOn b (Icc 0 u) := (continuous_subtype_val.comp_continuousOn hβ).mono hSub
    have hbD : MapsTo b (Icc 0 u) D := fun s _ ↦ (β s).2
    have hbEq : EqOn (E ∘ b) γ (Icc 0 u) := fun s hs ↦ hEq (hSub hs)
    have h := original_radial_norm_le_of_lift_prefix w hDstrict hGauss hγ hu.1 hbC hbD hbEq
    have hb0 : b 0 = x := congrArg Subtype.val hβ0
    rw [hb0] at h
    have hBound' : w₀ * ‖b u‖ ≤ B := h.trans (add_le_add le_rfl
      (hLmono u ⟨hu.1, hu.2.trans ht.2⟩))
    change (β u : ℂ) ∈ C
    rw [show C = closedBall (0 : ℂ) (B / w₀) from rfl, mem_closedBall, dist_zero_right,
      le_div_iff₀ hW₀, mul_comm ‖(β u : ℂ)‖]
    exact hBound'
  obtain ⟨β, hβ, hβ0, hEq⟩ := exists_path_lift_of_compact_prefix_bounds (p := P)
    (x := ⟨x, hDx⟩) hP hγ.1 hx0 hKc hxK (fun t ht b hb hb0 he u hu ↦ hBound t ht b hb hb0 he u hu)
  let b : ℝ → ℂ := Subtype.val ∘ β
  have hb : ContinuousOn b (Icc 0 1) := continuous_subtype_val.comp_continuousOn hβ
  have hb0 : b 0 = x := congrArg Subtype.val hβ0
  have hbEq : EqOn (E ∘ b) γ (Icc 0 1) := hEq
  have hbD : MapsTo b (Icc 0 1) D := fun s _ ↦ (β s).2
  refine ⟨b, hb, hb0, hbEq, hbD, fun t ht ↦ ?_⟩
  have hSub : Icc 0 t ⊆ Icc 0 1 := Icc_subset_Icc_right ht.2
  have h := original_radial_norm_le_of_lift_prefix w hDstrict hGauss hγ ht.1
    (hb.mono hSub) (hbD.mono_left hSub) (hbEq.mono hSub)
  rwa [hb0] at h

end WP.V5.Geometry.ConformalNormal.MetricConstruction
