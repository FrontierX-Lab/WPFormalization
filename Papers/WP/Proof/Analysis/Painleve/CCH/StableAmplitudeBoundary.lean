/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: boring
-/
import Papers.WP.Proof.Analysis.Painleve.CCH.StableHorizontalFixedPoint

/-! Boundary amplitudes of the constructed actual horizontal integral family. -/

noncomputable section

namespace WP.Analysis.PainleveSectorStable

open Set Filter MeasureTheory Complex
open WP.External.PainleveAnalytic
open WP.Analysis.PainleveBorel
open scoped Topology BoundedContinuousFunction

lemma stableWedge_atInfinity_neBot (s : Side) (R : ℝ) :
    NeBot (comap (fun z : WedgePoint s R => ‖(z : ℂ)‖) atTop) := by
  apply Filter.comap_neBot_iff.mpr
  intro U hU
  obtain ⟨B, hB⟩ := mem_atTop_sets.mp hU
  let t := max (max R B) 0
  have ht0 : 0 ≤ t := le_max_right _ _
  have htR : R ≤ t := (le_max_left R B).trans (le_max_left _ _)
  have htB : B ≤ t := (le_max_right R B).trans (le_max_left _ _)
  let z : WedgePoint s R := ⟨(t : ℂ), by
    refine ⟨by simpa using ht0, ?_, ?_⟩
    · simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero]
      linarith
    · rw [Complex.norm_of_nonneg ht0]
      exact htR⟩
  refine ⟨z, ?_⟩
  have hz : ‖(z : ℂ)‖ = t := Complex.norm_of_nonneg ht0
  rw [hz]
  exact hB t htB

lemma selectedTail_atInfinity_neBot (R : ℝ) :
    NeBot (comap (fun t : ↥(Ici R) => (t : ℝ)) atTop) := by
  let : Nonempty (↥(Ici R)) := ⟨⟨R, mem_Ici.mpr le_rfl⟩⟩
  rw [← atTop_Ici_eq R]
  infer_instance

lemma fixed_stableAmplitude_error {s : Side} {R D : ℝ}
    (hR : 0 < R) (hD : 0 ≤ D)
    (hc : Continuous (fun z : WedgePoint s R => actualNativeSolution s z))
    (hp : ∀ z : WedgePoint s R, ‖stableLinearPotential s z‖ ≤ D / ‖(z : ℂ)‖ ^ 2)
    (C : ℂ) (A : StableSpace s R)
    (hfix : ∀ z, A z = C + ∫ t : ℝ in Ioi 0, stableKernel A z t)
    (z : WedgePoint s R) :
    ‖A z - C‖ ≤ 2 * D * ‖A‖ / ‖(z : ℂ)‖ +
      ‖A‖ ^ 2 / (4 * Real.sqrt ‖(z : ℂ)‖) := by
  have hn : 0 < ‖(z : ℂ)‖ := hR.trans_le z.property.2.2
  have he : A z - C = ∫ t : ℝ in Ioi 0, stableKernel A z t := by rw [hfix z]; ring
  rw [he]
  exact norm_stableIntegral_le hR hD hc hp A z hn le_rfl

/-- The original infinity parameter is attained uniformly in the whole closed wedge. -/
theorem fixed_stableAmplitude_tendsto {s : Side} {R D : ℝ}
    (hR : 0 < R) (hD : 0 ≤ D)
    (hc : Continuous (fun z : WedgePoint s R => actualNativeSolution s z))
    (hp : ∀ z : WedgePoint s R, ‖stableLinearPotential s z‖ ≤ D / ‖(z : ℂ)‖ ^ 2)
    (C : ℂ) (A : StableSpace s R)
    (hfix : ∀ z, A z = C + ∫ t : ℝ in Ioi 0, stableKernel A z t) :
    Tendsto A (comap (fun z : WedgePoint s R => ‖(z : ℂ)‖) atTop) (𝓝 C) := by
  let L := comap (fun z : WedgePoint s R => ‖(z : ℂ)‖) atTop
  have hn : Tendsto (fun z : WedgePoint s R => ‖(z : ℂ)‖) L atTop := tendsto_comap
  have h1 : Tendsto (fun z : WedgePoint s R => 2 * D * ‖A‖ / ‖(z : ℂ)‖)
      L (𝓝 0) := tendsto_const_nhds.div_atTop hn
  have h2 : Tendsto (fun z : WedgePoint s R =>
      ‖A‖ ^ 2 / (4 * Real.sqrt ‖(z : ℂ)‖)) L (𝓝 0) := by
    have h := (tendsto_const_nhds (x := ‖A‖ ^ 2 / 4)).div_atTop
      (Real.tendsto_sqrt_atTop.comp hn)
    convert h using 1
    funext z
    dsimp only [Function.comp_def]
    ring
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun z => norm_nonneg (A z - C))
    (fixed_stableAmplitude_error hR hD hc hp C A hfix) (by simpa using h1.add h2)

lemma originalRay_norm {t : ℝ} (ht : 0 ≤ t) (φ : ℝ) : ‖ray φ t‖ = t := by
  rw [ray, norm_mul, Complex.norm_of_nonneg ht, Complex.norm_exp]
  simp [Complex.mul_re]

lemma selectedRay_re (s : Side) (t : ℝ) : (ray (sideSign s * Real.pi / 2) t).re = 0 := by
  cases s <;> simp [ray, sideSign, Complex.mul_re, Complex.mul_im, Complex.exp_re, neg_div]

lemma selectedRay_signed_im (s : Side) (t : ℝ) :
    sideSign s * (ray (sideSign s * Real.pi / 2) t).im = t := by
  cases s <;> simp [ray, sideSign, Complex.mul_re, Complex.mul_im, Complex.exp_im, neg_div]

lemma selectedRay_mem_stableWedge (s : Side) {R t : ℝ} (hR : 0 < R) (ht : R ≤ t) :
    ray (sideSign s * Real.pi / 2) t ∈ stableWedge s R := by
  refine ⟨by rw [selectedRay_re], ?_, ?_⟩
  · rw [selectedRay_re, selectedRay_signed_im]
    linarith
  · rw [originalRay_norm (hR.trans_le ht).le]
    exact ht

/-- The actual original ray, with its genuine eventual domain written as a subtype. -/
def selectedWedgePoint (s : Side) {R : ℝ} (hR : 0 < R) (t : ↥(Ici R)) : WedgePoint s R :=
  ⟨ray (sideSign s * Real.pi / 2) t, selectedRay_mem_stableWedge s hR t.property⟩

lemma selectedWedgePoint_norm (s : Side) {R : ℝ} (hR : 0 < R) (t : ↥(Ici R)) :
    ‖(selectedWedgePoint s hR t : ℂ)‖ = (t : ℝ) :=
  originalRay_norm (hR.trans_le t.property).le _

/-- The same parameter is attained at the selected imaginary boundary, not just
on closed cones strictly inside the right half-plane. -/
theorem fixed_stableAmplitude_selected_limit {s : Side} {R D : ℝ}
    (hR : 0 < R) (hD : 0 ≤ D)
    (hc : Continuous (fun z : WedgePoint s R => actualNativeSolution s z))
    (hp : ∀ z : WedgePoint s R, ‖stableLinearPotential s z‖ ≤ D / ‖(z : ℂ)‖ ^ 2)
    (C : ℂ) (A : StableSpace s R)
    (hfix : ∀ z, A z = C + ∫ t : ℝ in Ioi 0, stableKernel A z t) :
    Tendsto (fun t : ↥(Ici R) => A (selectedWedgePoint s hR t))
      (comap (fun t : ↥(Ici R) => (t : ℝ)) atTop) (𝓝 C) := by
  have ht : Tendsto (selectedWedgePoint s hR)
      (comap (fun t : ↥(Ici R) => (t : ℝ)) atTop)
      (comap (fun z : WedgePoint s R => ‖(z : ℂ)‖) atTop) := by
    apply tendsto_comap_iff.mpr
    simpa only [Function.comp_def, selectedWedgePoint_norm] using
      (tendsto_comap : Tendsto (fun t : ↥(Ici R) => (t : ℝ))
        (comap (fun t : ↥(Ici R) => (t : ℝ)) atTop) atTop)
  exact (fixed_stableAmplitude_tendsto hR hD hc hp C A hfix).comp ht

lemma fixed_stableAmplitude_ne_zero {s : Side} {R D : ℝ}
    (hR : 0 < R) (hD : 0 ≤ D)
    (hc : Continuous (fun z : WedgePoint s R => actualNativeSolution s z))
    (hp : ∀ z : WedgePoint s R, ‖stableLinearPotential s z‖ ≤ D / ‖(z : ℂ)‖ ^ 2)
    (C : ℂ) (hC : C ≠ 0) (A : StableSpace s R)
    (hfix : ∀ z, A z = C + ∫ t : ℝ in Ioi 0, stableKernel A z t) : A ≠ 0 := by
  intro he
  have hlim := fixed_stableAmplitude_tendsto hR hD hc hp C A hfix
  let := stableWedge_atInfinity_neBot s R
  have hz : Tendsto A (comap (fun z : WedgePoint s R => ‖(z : ℂ)‖) atTop) (𝓝 0) := by
    rw [he]
    convert (tendsto_const_nhds : Tendsto (fun _ : WedgePoint s R => (0 : ℂ))
      (comap (fun z : WedgePoint s R => ‖(z : ℂ)‖) atTop) (𝓝 0)) using 1
    funext z
    rfl
  exact hC (tendsto_nhds_unique hlim hz)

/-- Reconstruction in the original variable; no ODE or NativeSmall instance
is asserted merely by defining this integral candidate. -/
def stableReconstruction {s : Side} {R : ℝ} (A : StableSpace s R)
    (z : WedgePoint s R) : ℂ :=
  actualNativeSolution s z + Complex.exp (-(z : ℂ)) / Complex.sqrt (z : ℂ) * A z

lemma stableReconstruction_amplitude {s : Side} {R : ℝ} (hR : 0 < R)
    (A : StableSpace s R) (z : WedgePoint s R) :
    Complex.sqrt (z : ℂ) * Complex.exp (z : ℂ) *
        (stableReconstruction A z - actualNativeSolution s z) = A z := by
  have hs : Complex.sqrt (z : ℂ) ≠ 0 := by
    intro he
    have hsq : Complex.sqrt (z : ℂ) ^ 2 = (z : ℂ) :=
      Complex.cpow_nat_inv_pow _ (by norm_num)
    rw [he, zero_pow (by norm_num)] at hsq
    exact stableWedge_ne_zero hR z.property hsq.symm
  unfold stableReconstruction
  rw [add_sub_cancel_left, Complex.exp_neg]
  field_simp [hs, Complex.exp_ne_zero]

/-- Zero-parameter fixed points in the actual contraction ball are exactly zero. -/
theorem fixed_stableAmplitude_zero {s : Side} {R D : ℝ}
    (hR : 0 < R) (hD : 0 ≤ D)
    (hc : Continuous (fun z : WedgePoint s R => actualNativeSolution s z))
    (hp : ∀ z : WedgePoint s R, ‖stableLinearPotential s z‖ ≤ D / ‖(z : ℂ)‖ ^ 2)
    (hsmall : 2 * D / R + 1 / (2 * Real.sqrt R) ≤ 1 / 2)
    (A : StableSpace s R) (hA : ‖A‖ ≤ 1)
    (hfix : ∀ z, A z = 0 + ∫ t : ℝ in Ioi 0, stableKernel A z t) : A = 0 := by
  apply stableFixedPoint_unique hR hD (by norm_num : (0 : ℝ) ≤ 1)
    hc hp 0 hsmall A 0 hA (by simp) hfix
  intro z
  simp [stableKernel, stableNonlinearity]

/-- The already constructed canonical native solution has zero selected-ray
exponential amplitude. This is a theorem about the same actual function. -/
theorem actualNativeSolution_selected_amplitude_zero (s : Side) :
    Tendsto (fun t : ℝ => Complex.sqrt (ray (sideSign s * Real.pi / 2) t) *
      Complex.exp (ray (sideSign s * Real.pi / 2) t) *
        actualNativeSolution s (ray (sideSign s * Real.pi / 2) t)) atTop (𝓝 0) := by
  obtain ⟨C, R, _, hR, _, hbound⟩ := actualNativeSolution_closed_wedge s
  have hlim : Tendsto (fun t : ℝ => C * Real.rpow t (-(7 / 2 : ℝ))) atTop (𝓝 0) := by
    simpa only [Real.rpow_eq_pow, mul_zero] using (tendsto_const_nhds (x := C)).mul
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 7 / 2))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun t => norm_nonneg _)) _ hlim
  filter_upwards [eventually_ge_atTop R] with t ht
  have ht0 : 0 < t := hR.trans_le ht
  have hz := selectedRay_mem_stableWedge s hR ht
  have hh := hbound _ hz
  rw [originalRay_norm ht0.le] at hh
  rw [norm_mul, norm_mul, complex_norm_sqrt, originalRay_norm ht0.le,
    Complex.norm_exp, selectedRay_re, Real.exp_zero, mul_one]
  apply (mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg _)).trans_eq
  have he := Real.rpow_add ht0 (1 / 2 : ℝ) (-4)
  rw [show (1 / 2 : ℝ) + -4 = -(7 / 2 : ℝ) by norm_num] at he
  rw [Real.sqrt_eq_rpow]
  simp only [Real.rpow_eq_pow]
  calc
    _ = C * (t ^ (1 / 2 : ℝ) * t ^ (-4 : ℝ)) := by ring
    _ = _ := congrArg (fun x : ℝ => C * x) he.symm

/-- The constructed actual integral family reaches its prescribed parameter
uniformly on the full closed wedge and on the original selected boundary ray. -/
theorem exists_actual_stableAmplitude_with_limit (s : Side) (C : ℂ) :
    ∃ R : ℝ, ∃ hR : 0 < R, ∃ A : StableSpace s R,
      ‖A‖ ≤ 2 * ‖C‖ + 1 ∧
      (∀ z, A z = C + ∫ t : ℝ in Ioi 0, stableKernel A z t) ∧
      Tendsto A (comap (fun z : WedgePoint s R => ‖(z : ℂ)‖) atTop) (𝓝 C) ∧
      Tendsto (fun t : ↥(Ici R) =>
        Complex.sqrt (selectedWedgePoint s hR t : ℂ) *
          Complex.exp (selectedWedgePoint s hR t : ℂ) *
          stableReconstruction A (selectedWedgePoint s hR t))
        (comap (fun t : ↥(Ici R) => (t : ℝ)) atTop) (𝓝 C) := by
  obtain ⟨R, D, hR, hD, hc, hp, _, A, hA, hfix⟩ := exists_actual_stableAmplitude_data s C
  have hAlim := fixed_stableAmplitude_tendsto hR hD hc hp C A hfix
  have hselected := fixed_stableAmplitude_selected_limit hR hD hc hp C A hfix
  have ht : Tendsto (fun t : ↥(Ici R) => (t : ℝ))
      (comap (fun t : ↥(Ici R) => (t : ℝ)) atTop) atTop := tendsto_comap
  have hzero := (actualNativeSolution_selected_amplitude_zero s).comp ht
  refine ⟨R, hR, A, hA, hfix, hAlim, ?_⟩
  have hsum := hzero.add hselected
  simp only [zero_add] at hsum
  apply hsum.congr'
  apply Eventually.of_forall
  intro t
  have he := stableReconstruction_amplitude hR A (selectedWedgePoint s hR t)
  change Complex.sqrt _ * Complex.exp _ * actualNativeSolution s _ + A _ =
    Complex.sqrt _ * Complex.exp _ * stableReconstruction A _
  dsimp only [selectedWedgePoint, Subtype.coe_mk] at he ⊢
  rw [← he]
  ring

/-- The zero member produced by the actual contraction construction is exactly
the canonical actual background throughout its genuine closed wedge. -/
theorem exists_actual_zero_stableReconstruction (s : Side) :
    ∃ R : ℝ, 0 < R ∧ ∃ A : StableSpace s R,
      (∀ z, A z = 0 + ∫ t : ℝ in Ioi 0, stableKernel A z t) ∧ A = 0 ∧
      ∀ z : WedgePoint s R, stableReconstruction A z = actualNativeSolution s z := by
  obtain ⟨R, D, hR, hD, hc, hp, hsmall, A, hA, hfix⟩ :=
    exists_actual_stableAmplitude_data s 0
  have hsmall' : 2 * D / R + 1 / (2 * Real.sqrt R) ≤ 1 / 2 := by
    simpa using hsmall.le
  have hA' : ‖A‖ ≤ 1 := by simpa using hA
  have hz := fixed_stableAmplitude_zero hR hD hc hp hsmall' A hA' hfix
  refine ⟨R, hR, A, hfix, hz, ?_⟩
  intro z
  simp [stableReconstruction, hz]

end WP.Analysis.PainleveSectorStable
