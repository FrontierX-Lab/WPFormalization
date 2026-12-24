import Papers.WP.Proof.Geometry.HoroballStripArea
import Papers.WP.Proof.Geometry.NativeQuotientGeometry.Area

/-! Exact vertical area tail above the developed red boundary in the
upper-half-plane chart. The horizontal subset can be a contour window. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open Set MeasureTheory Metric Filter
open scoped UpperHalfPlane ENNReal MatrixGroups Topology

namespace WP.V5.Brownian.BC

/-- The literal strip above a horizontal window and the red bottom scaled
by the vertical factor `exp u`. -/
def developedAbove (bottom : ℝ → ℝ) (S : Set ℝ) (u : ℝ) : Set ℍ :=
  {z | z.re ∈ S ∧ bottom z.re * Real.exp u < z.im}

theorem measurableSet_developedAbove {bottom : ℝ → ℝ} {S : Set ℝ}
    (h : Measurable bottom) (hS : MeasurableSet S) (u : ℝ) :
    MeasurableSet (developedAbove bottom S u) :=
  (UpperHalfPlane.continuous_re.measurable hS).inter
    (measurableSet_lt ((h.comp UpperHalfPlane.continuous_re.measurable).mul_const _)
      UpperHalfPlane.continuous_im.measurable)

private theorem complex_image_developedAbove (bottom : ℝ → ℝ) (S : Set ℝ) (u : ℝ)
    (hPos : ∀ x ∈ S, 0 < bottom x) :
    UpperHalfPlane.coe '' developedAbove bottom S u =
      Complex.measurableEquivRealProd.symm ''
        {p : ℝ × ℝ | p.1 ∈ S ∧ bottom p.1 * Real.exp u < p.2} := by
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨(w.re,w.im),hw,rfl⟩
  · rintro ⟨p,hp,rfl⟩
    have hY : 0 < p.2 := (mul_pos (hPos _ hp.1) (Real.exp_pos _)).trans hp.2
    exact ⟨⟨⟨p.1,p.2⟩,hY⟩,hp,rfl⟩

/-- On the actual Poincare area, every developed vertical column has the
physical density `dx / (bottom(x) * exp u)` over its abscissa. -/
theorem volume_developedAbove (bottom : ℝ → ℝ) (S : Set ℝ) (u : ℝ)
    (h : Measurable bottom) (hS : MeasurableSet S) (hPos : ∀ x ∈ S, 0 < bottom x) :
    volume (developedAbove bottom S u) =
      ∫⁻ x : ℝ in S, ENNReal.ofReal (1 / (bottom x * Real.exp u)) := by
  rw [UpperHalfPlane.volume_eq_lintegral, complex_image_developedAbove bottom S u hPos,
    ← Complex.volume_preserving_equiv_real_prod.symm.setLIntegral_comp_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding]
  simp_rw [WP.Geometry.HyperbolicArea.density_eq_ofReal]
  let D : Set (ℝ × ℝ) := {p | p.1 ∈ S ∧ bottom p.1 * Real.exp u < p.2}
  let f (p : ℝ × ℝ) := ENNReal.ofReal (1 / p.2 ^ 2)
  have hD : MeasurableSet D := (measurable_fst hS).inter
    (measurableSet_lt ((h.comp measurable_fst).mul_const _) measurable_snd)
  have hf : Measurable f := (measurable_const.div (measurable_snd.pow_const _)).ennreal_ofReal
  change (∫⁻ p : ℝ × ℝ in D, f p ∂volume.prod volume) = _
  rw [← lintegral_indicator hD, lintegral_prod _ (hf.indicator hD).aemeasurable,
    ← lintegral_indicator hS]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx]
    have he : (fun y : ℝ => D.indicator f (x,y)) =
        (Ioi (bottom x * Real.exp u)).indicator (fun y : ℝ => ENNReal.ofReal (1 / y^2)) := by
      funext y
      simp [D,f,hx,Set.indicator]
    rw [he,lintegral_indicator measurableSet_Ioi]
    exact WP.Geometry.HyperbolicCusps.lintegral_inverse_square_height _
      (mul_pos (hPos _ hx) (Real.exp_pos _))
  · rw [indicator_of_notMem hx]
    simp [D,hx,Set.indicator]

/-- The vertical cumulative tail above any developed horizontal window
is the exact exponential factor times the full area of that window. -/
theorem volume_developedAbove_tail (bottom : ℝ → ℝ) (S : Set ℝ) (u : ℝ)
    (h : Measurable bottom) (hS : MeasurableSet S) (hPos : ∀ x ∈ S, 0 < bottom x) :
    volume (developedAbove bottom S u) = ENNReal.ofReal (Real.exp (-u)) *
      volume (developedAbove bottom S 0) := by
  rw [volume_developedAbove bottom S u h hS hPos,volume_developedAbove bottom S 0 h hS hPos]
  simp only [Real.exp_zero,mul_one]
  rw [← lintegral_const_mul _ (by fun_prop : Measurable (fun x : ℝ => ENNReal.ofReal (1 / bottom x)))]
  apply lintegral_congr
  intro x
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,Real.exp_neg]
  congr 1
  by_cases hZero : bottom x = 0
  · simp [hZero]
  · field_simp [hZero,(Real.exp_pos u).ne']

/-- The same vertical tail across zero-height abscissas follows
by monotone exhaustion with strictly positive measurement floors. -/
theorem volume_developedAbove_tail_of_measurable (bottom : ℝ → ℝ) (S : Set ℝ) (u : ℝ)
    (h : Measurable bottom) (hS : MeasurableSet S) :
    volume (developedAbove bottom S u) = ENNReal.ofReal (Real.exp (-u)) *
      volume (developedAbove bottom S 0) := by
  let e (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  let b (n : ℕ) (x : ℝ) := max (bottom x) (e n)
  let A (d : ℝ) (n : ℕ) := developedAbove (b n) S d
  have hE : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hM (n : ℕ) : Measurable (b n) := h.max measurable_const
  have hP (n : ℕ) : ∀ x ∈ S, 0 < b n x := fun x _ =>
    (div_pos one_pos (by positivity : 0 < (n:ℝ)+1)).trans_le (le_max_right _ _)
  have hMono (d : ℝ) : Monotone (A d) := by
    intro n m hnm z hz
    have hnm' : (n:ℝ) ≤ (m:ℝ) := Nat.cast_le.mpr hnm
    have he : e m ≤ e n := one_div_le_one_div_of_le (by positivity)
      (add_le_add_left hnm' _)
    have hb : b m z.re ≤ b n z.re := max_le_max_left _ he
    exact ⟨hz.1,(mul_le_mul_of_nonneg_right hb (Real.exp_pos d).le).trans_lt hz.2⟩
  have hUnion (d : ℝ) : (⋃ n, A d n) = developedAbove bottom S d := by
    ext z
    constructor
    · intro hz
      obtain ⟨n,hn⟩ := mem_iUnion.mp hz
      exact ⟨hn.1,(mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos d).le).trans_lt hn.2⟩
    · intro hz
      have hExp := Real.exp_pos d
      obtain ⟨n,hn⟩ := (hE.eventually_lt_const (div_pos z.im_pos hExp)).exists
      have hb : b n z.re < z.im / Real.exp d :=
        max_lt_iff.mpr ⟨(lt_div_iff₀ hExp).mpr hz.2,hn⟩
      exact mem_iUnion.mpr ⟨n,hz.1,(lt_div_iff₀ hExp).mp hb⟩
  rw [←hUnion u,Monotone.measure_iUnion (hMono u),←hUnion 0,
    Monotone.measure_iUnion (hMono 0),ENNReal.mul_iSup]
  congr 1
  funext n
  exact volume_developedAbove_tail (b n) S u (hM n) hS (hP n)

/-- Vertical projection to the original red boundary point in the
actual Poincare metric is determined by the logarithmic height ratio. -/
theorem dist_developed_vertical (bottom : ℝ → ℝ) (z : ℍ) (hb : 0 < bottom z.re)
    (hz : bottom z.re ≤ z.im) :
    dist z (⟨⟨z.re,bottom z.re⟩,hb⟩ : ℍ) = Real.log z.im - Real.log (bottom z.re) := by
  rw [UpperHalfPlane.dist_of_re_eq (by rfl),Real.dist_eq]
  exact abs_of_nonneg (sub_nonneg.mpr ((Real.log_le_log_iff hb z.im_pos).mpr hz))

/-- Above a positive red bottom, the area tail of the actual vertical
distance uses the very same exponential height threshold. -/
theorem developedAbove_iff_dist_vertical {bottom : ℝ → ℝ} {S : Set ℝ} {z : ℍ} {u : ℝ}
    (hz : z ∈ developedAbove bottom S 0) (hb : 0 < bottom z.re) :
    z ∈ developedAbove bottom S u ↔ u < dist z (⟨⟨z.re,bottom z.re⟩,hb⟩ : ℍ) := by
  have hY : bottom z.re < z.im := by simpa only [Real.exp_zero,mul_one] using hz.2
  rw [dist_developed_vertical bottom z hb hY.le]
  change (z.re ∈ S ∧ bottom z.re * Real.exp u < z.im) ↔ _
  rw [and_iff_right hz.1,lt_sub_iff_add_lt,add_comm,← Real.log_exp u,
    ← Real.log_mul hb.ne' (Real.exp_pos _).ne',Real.log_lt_log_iff (mul_pos hb (Real.exp_pos _)) z.im_pos]
  simp only [Real.log_exp]

open WP.V5.Local WP.V5.Local.Representation WP.V5.Stage1.NativeQuotient

/-- In an injectively developed contour window, the same exponential tail
holds for the normalized original quotient area. -/
theorem native_normalized_area_developed_vertical_tail (Γ : SurfaceGroup)
    (bottom : ℝ → ℝ) (S : Set ℝ) (u : ℝ) (hu : 0 ≤ u)
    (h : Measurable bottom) (hS : MeasurableSet S) (hPos : ∀ x ∈ S, 0 < bottom x)
    (hInj : InjOn (projection Γ) (developedAbove bottom S 0)) :
    let μ := (area Γ univ)⁻¹ • area Γ
    μ (projection Γ '' developedAbove bottom S u) =
      ENNReal.ofReal (Real.exp (-u)) * μ (projection Γ '' developedAbove bottom S 0) := by
  intro μ
  have hSub : developedAbove bottom S u ⊆ developedAbove bottom S 0 := by
    intro z hz
    refine ⟨hz.1,?_⟩
    rw [Real.exp_zero,mul_one]
    exact (le_mul_of_one_le_right (hPos _ hz.1).le (Real.one_le_exp hu)).trans_lt hz.2
  change ((area Γ univ)⁻¹ • area Γ) (projection Γ '' _) = _
  rw [Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul,
    native_area_image Γ (measurableSet_developedAbove h hS u) (hInj.mono hSub),
    native_area_image Γ (measurableSet_developedAbove h hS 0) hInj,
    volume_developedAbove_tail bottom S u h hS hPos]
  ac_rfl

end WP.V5.Brownian.BC
