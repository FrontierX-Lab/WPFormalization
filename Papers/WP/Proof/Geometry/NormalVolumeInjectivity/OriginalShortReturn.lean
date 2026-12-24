import Papers.WP.Proof.Geometry.NormalVolumeInjectivity.OriginalGeodesicLoop
import Papers.WP.Proof.Geometry.NormalVolumeInjectivity.OriginalExponentialPathLift

/-! A collision below the nonsingular range produces a true short original
based geodesic loop, without an independent cut-locus theorem. -/

noncomputable section
set_option autoImplicit false
open Filter Function InnerProductSpace Metric Set
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

namespace WP.V5.Geometry.ConformalNormal.MetricConstruction

open WP.V5.Geometry.ConformalNormal.VolumeInjectivity

variable {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ, ℂ) ω M] {A : CountableAtlas M} (w : AtlasWeight M A)

omit [MetricSpace M] [CompactSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M] in
private theorem injective_first_return_parameter {F : ℂ → M} {γ : ℝ → M} {x y : ℂ}
    (hxy : x ≠ y) (hPos : 0 < ‖x‖) (hNorm : ‖x‖ = ‖y‖)
    (hFirst : ∀ a b : ℂ, ‖a‖ ≤ ‖x‖ → ‖b‖ ≤ ‖x‖ → F a = F b →
      a = b ∨ (‖a‖ = ‖x‖ ∧ ‖b‖ = ‖x‖))
    (hL : ∀ t : ℝ, γ t = F ((2 * t) • x))
    (hR : ∀ t : ℝ, γ t = F ((2 * (1 - t)) • y)) :
    InjOn γ (Ico 0 1) := by
  suffices ordered : ∀ s ∈ Ico (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1, s < t → γ s ≠ γ t by
    intro s hs t ht he
    exact le_antisymm (not_lt.mp (fun h ↦ ordered t ht s hs h he.symm))
      (not_lt.mp (fun h ↦ ordered s hs t ht h he))
  intro s hs t ht hst hEq
  have hs0 := hs.1
  have ht1 := ht.2
  by_cases htL : t ≤ 1 / 2
  · have hls : 0 ≤ 2 * s := by linarith
    have hlt : 0 ≤ 2 * t := by linarith
    have hsN : ‖(2 * s) • x‖ < ‖x‖ := by
      rw [norm_smul, Real.norm_of_nonneg hls]
      simpa only [one_mul] using mul_lt_mul_of_pos_right (show 2 * s < 1 by linarith) hPos
    have htN : ‖(2 * t) • x‖ ≤ ‖x‖ := by
      rw [norm_smul, Real.norm_of_nonneg hlt]
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (show 2 * t ≤ 1 by linarith) hPos.le
    rw [hL, hL] at hEq
    rcases hFirst _ _ hsN.le htN hEq with he | he
    · have hn := congrArg norm he
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hls, Real.norm_of_nonneg hlt] at hn
      nlinarith only [hn, mul_pos (sub_pos.mpr hst) hPos]
    · exact hsN.ne he.1
  · by_cases hsR : 1 / 2 ≤ s
    · have hls : 0 ≤ 2 * (1 - s) := by linarith
      have hlt : 0 ≤ 2 * (1 - t) := by linarith
      have hsN : ‖(2 * (1 - s)) • y‖ ≤ ‖x‖ := by
        rw [norm_smul, Real.norm_of_nonneg hls, ← hNorm]
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (show 2 * (1 - s) ≤ 1 by linarith) hPos.le
      have htN : ‖(2 * (1 - t)) • y‖ < ‖x‖ := by
        rw [norm_smul, Real.norm_of_nonneg hlt, ← hNorm]
        simpa only [one_mul] using
          mul_lt_mul_of_pos_right (show 2 * (1 - t) < 1 by linarith) hPos
      rw [hR, hR] at hEq
      rcases hFirst _ _ hsN htN.le hEq with he | he
      · have hn := congrArg norm he
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hls, Real.norm_of_nonneg hlt, ← hNorm] at hn
        nlinarith only [hn, mul_pos (sub_pos.mpr hst) hPos]
      · exact htN.ne he.2
    · have hls : 0 ≤ 2 * s := by linarith
      have hlt : 0 < 2 * (1 - t) := by linarith
      have hsN : ‖(2 * s) • x‖ < ‖x‖ := by
        rw [norm_smul, Real.norm_of_nonneg hls]
        simpa only [one_mul] using
          mul_lt_mul_of_pos_right (show 2 * s < 1 by linarith) hPos
      have htN : ‖(2 * (1 - t)) • y‖ < ‖x‖ := by
        rw [norm_smul, Real.norm_of_nonneg hlt.le, ← hNorm]
        simpa only [one_mul] using
          mul_lt_mul_of_pos_right (show 2 * (1 - t) < 1 by linarith) hPos
      rw [hL s, hR t] at hEq
      rcases hFirst _ _ hsN.le htN.le hEq with he | he
      · have hn := congrArg norm he
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hls, Real.norm_of_nonneg hlt.le,
          ← hNorm] at hn
        have heT : 2 * s = 2 * (1 - t) := mul_right_cancel₀ hPos.ne' hn
        rw [heT] at he
        exact hxy (smul_right_injective ℂ hlt.ne' he)
      · exact hsN.ne he.1

omit [CompactSpace M] in
/-- In the nonsingular range of the literal exponential, a collision at a
radius (R) gives a genuine nonconstant original loop of length less than
twice the physical radius. -/
theorem original_short_return_of_exponential_collision
    (hComplete : GeodesicallyComplete w) (hw : SmoothWeight M w) (p : M)
    {R r : ℝ} (hRr : R < r)
    (hCont : ContinuousOn (exponential w p) (ball (0 : ℂ) r))
    (hD : ∀ x ∈ ball (0 : ℂ) r,
      let i := chartIndex A (exponential w p x)
      ∃ L : ℂ ≃L[ℝ] ℂ, HasStrictFDerivAt
        ((A.chart i) ∘ exponential w p) (L : ℂ →L[ℝ] ℂ) x)
    (hGauss : ∀ i x, x ∈ ball (0 : ℂ) r →
      exponential w p x ∈ (A.chart i).source →
      let F := (A.chart i) ∘ exponential w p
      let L := fderiv ℝ F x
      ∀ a : ℂ, w.weight i (F x) * ⟪L x, L a⟫_ℝ = pointWeight w p * ⟪x, a⟫_ℝ)
    {a b : ℂ} (ha : ‖a‖ < R) (hb : ‖b‖ < R) (hab : a ≠ b)
    (hCollision : exponential w p a = exponential w p b) :
    ∃ l : ℝ, 0 < l ∧ l < Real.sqrt (pointWeight w p) * R ∧
      ∃ v : ℂ, ∃ γ : ℝ → M, InitialGeodesic w p v γ ∧ γ 1 = p ∧
        curveLength w γ = ENNReal.ofReal (2 * l) ∧ InjOn γ (Ico 0 1) := by
  let E := exponential w p
  have hLoc (x : ℂ) (hx : x ∈ ball (0 : ℂ) r) : ∃ U ∈ 𝓝 x, InjOn E U := by
    let i := chartIndex A (E x)
    let F := (A.chart i) ∘ E
    obtain ⟨L, hX⟩ := hD x hx
    let e := hX.toOpenPartialHomeomorph F
    have hxE : x ∈ e.source := hX.mem_toOpenPartialHomeomorph_source
    refine ⟨e.source, e.open_source.mem_nhds hxE, fun u hu v hv huv ↦ ?_⟩
    apply e.injOn hu hv
    change (A.chart i) (E u) = (A.chart i) (E v)
    rw [huv]
  obtain ⟨x, y, hxy, hExp, hxR, hyR, hMin⟩ :=
    exists_first_radial_collision hRr hCont hLoc ha hb hab hCollision
  have terminal (x y : ℂ) (hxy : x ≠ y) (hExp : E x = E y) (hxR : ‖x‖ < R)
      (hyR : ‖y‖ < R)
      (hMin : ∀ a b : ℂ, ‖a‖ ≤ R → ‖b‖ ≤ R → a ≠ b → E a = E b →
        max ‖x‖ ‖y‖ ≤ max ‖a‖ ‖b‖) :
      ‖x‖ = ‖y‖ ∧
      let i := chartIndex A (E x)
      let F := (A.chart i) ∘ E
      DifferentiableAt ℝ F x ∧ DifferentiableAt ℝ F y ∧
        fderiv ℝ F y y = -(fderiv ℝ F x x) := by
    let q := E x
    let i := chartIndex A q
    let e := A.chart i
    let F := e ∘ E
    have hxB : x ∈ ball (0 : ℂ) r := by
      simpa only [mem_ball, dist_zero_right] using hxR.trans hRr
    have hyB : y ∈ ball (0 : ℂ) r := by
      simpa only [mem_ball, dist_zero_right] using hyR.trans hRr
    have hxE : E x ∈ e.source := chartIndex_mem A q
    have hExy : E x = E y := hExp
    have hyE : E y ∈ e.source := hExy ▸ hxE
    have hFxy : F x = F y := congrArg e hExp
    obtain ⟨L₁, hX⟩ := hD x hxB
    obtain ⟨L₂, hY'⟩ := hD y hyB
    have hY : HasStrictFDerivAt F (L₂ : ℂ →L[ℝ] ℂ) y := by
      have hI : chartIndex A (E y) = i := congrArg (chartIndex A) hExp.symm
      rwa [hI] at hY'
    let n := w.weight i (F x)
    have hn : 0 < n := w.positive i _ (e.map_source hxE)
    have hDx : fderiv ℝ F x = L₁.toContinuousLinearMap := hX.hasFDerivAt.fderiv
    have hDy : fderiv ℝ F y = L₂.toContinuousLinearMap := hY.hasFDerivAt.fderiv
    have hGauss₁ : ∀ z : ℂ, n * ⟪L₁ x, L₁ z⟫_ℝ = pointWeight w p * ⟪x, z⟫_ℝ := by
      have hG := hGauss i x hxB hxE
      change ∀ z : ℂ, n * ⟪fderiv ℝ F x x, fderiv ℝ F x z⟫_ℝ =
        pointWeight w p * ⟪x, z⟫_ℝ at hG
      rw [hDx] at hG
      exact hG
    have hGauss₂ : ∀ z : ℂ, n * ⟪L₂ y, L₂ z⟫_ℝ = pointWeight w p * ⟪y, z⟫_ℝ := by
      have hG := hGauss i y hyB hyE
      change ∀ z : ℂ, w.weight i (F y) * ⟪fderiv ℝ F y y, fderiv ℝ F y z⟫_ℝ =
        pointWeight w p * ⟪y, z⟫_ℝ at hG
      rw [hDy, ← hFxy] at hG
      exact hG
    have hSame : ∀ᶠ z : ℂ × ℂ in 𝓝 (x, y), F z.1 = F z.2 → E z.1 = E z.2 := by
      have hXc : ContinuousAt (fun z : ℂ × ℂ ↦ E z.1) (x, y) := by
        change ContinuousAt (E ∘ Prod.fst) (x, y)
        exact (hCont.continuousAt (isOpen_ball.mem_nhds hxB)).comp continuous_fst.continuousAt
      have hYc : ContinuousAt (fun z : ℂ × ℂ ↦ E z.2) (x, y) := by
        change ContinuousAt (E ∘ Prod.snd) (x, y)
        exact (hCont.continuousAt (isOpen_ball.mem_nhds hyB)).comp continuous_snd.continuousAt
      filter_upwards [hXc.eventually_mem (e.open_source.mem_nhds hxE),
        hYc.eventually_mem (e.open_source.mem_nhds hyE)] with z h₁ h₂ hE
      exact e.injOn h₁ h₂ hE
    obtain ⟨hEqual, hop⟩ := first_collision_radial_tangents_opposite
      (pointWeight_pos w p) hn hxR hyR hxy hFxy hSame hMin hX hY hGauss₁ hGauss₂
    refine ⟨hEqual, hX.hasFDerivAt.differentiableAt, hY.hasFDerivAt.differentiableAt, ?_⟩
    change fderiv ℝ F y y = -(fderiv ℝ F x x)
    rw [hDy, hDx]
    exact hop
  obtain ⟨hEqual, hX, hY, hOpp⟩ := terminal x y hxy hExp hxR hyR hMin
  obtain ⟨γ, hγ, hγ1, hLength, hL, hR⟩ :=
    original_geodesic_loop_of_opposite_terminal_rays w hw hComplete hExp hX hY hOpp
  have hx0 : 0 < ‖x‖ := by
    by_contra! hx
    have hxr : ‖x‖ = 0 := le_antisymm hx (norm_nonneg _)
    have hyr : ‖y‖ = 0 := hEqual.symm.trans hxr
    exact hxy ((norm_eq_zero.mp hxr).trans (norm_eq_zero.mp hyr).symm)
  let l := Real.sqrt (pointWeight w p) * ‖x‖
  have hPos := Real.sqrt_pos.mpr (pointWeight_pos w p)
  refine ⟨l, mul_pos hPos hx0, mul_lt_mul_of_pos_left hxR hPos, _, γ, hγ, hγ1, hLength, ?_⟩
  apply injective_first_return_parameter hxy hx0 hEqual _ hL hR
  intro u v hu hv hUV
  by_cases hEq : u = v
  · exact Or.inl hEq
  · have hMax : max ‖u‖ ‖v‖ = ‖x‖ := by
      apply le_antisymm (max_le hu hv)
      simpa only [← hEqual, max_self] using
        hMin u v (hu.trans hxR.le) (hv.trans hxR.le) hEq hUV
    have hMin' (a b : ℂ) (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) (hab : a ≠ b)
        (he : E a = E b) : max ‖u‖ ‖v‖ ≤ max ‖a‖ ‖b‖ := by
      rw [hMax, ← max_self ‖x‖]
      simpa only [← hEqual] using hMin a b ha hb hab he
    have hUVEq := (terminal u v hEq hUV (hu.trans_lt hxR) (hv.trans_lt hxR) hMin').1
    have hu' : ‖u‖ = ‖x‖ := by simpa only [← hUVEq, max_self] using hMax
    exact Or.inr ⟨hu', hUVEq.symm.trans hu'⟩

end WP.V5.Geometry.ConformalNormal.MetricConstruction
