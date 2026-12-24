import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-! Local concavity along a segment gives global affine support. -/

noncomputable section
set_option autoImplicit false

namespace WP.Geometry

open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Continuous functions which are concave in a relative neighborhood of
each point of a convex domain are concave there. Along a chord, a small
strict quadratic perturbation rules out any negative interior minimum. -/
theorem concaveOn_of_local_ball {U : Set E} (hU : Convex ℝ U) {f : E → ℝ}
    (hf : ContinuousOn f U)
    (hLocal : ∀ x ∈ U, ∃ r > 0, ConcaveOn ℝ (U ∩ Metric.ball x r) f) :
    ConcaveOn ℝ U f := by
  refine ⟨hU, ?_⟩
  intro x hx y hy a b ha hb hab
  by_contra! hBad
  let line (t : ℝ) : E := (1 - t) • x + t • y
  let chord (t : ℝ) : ℝ := (1 - t) * f x + t * f y
  have hLine : Continuous line := by
    dsimp [line]
    fun_prop
  have hMem : MapsTo line (Icc 0 1) U := by
    intro t ht
    exact hU hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hB : b ∈ Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
  have hGap : f (line b) - chord b < 0 := by
    have hea : 1 - b = a := by linarith
    simpa only [line, chord, hea, smul_eq_mul, sub_lt_zero] using hBad
  let δ := -(f (line b) - chord b) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let g (t : ℝ) : ℝ := f (line t) - chord t + δ * (t * (1 - t))
  have hg : ContinuousOn g (Icc 0 1) := by
    dsimp only [g]
    apply ContinuousOn.add
    · exact (hf.comp hLine.continuousOn hMem).sub (by dsimp [chord]; fun_prop)
    · exact Continuous.continuousOn (by fun_prop)
  have hZero : g 0 = 0 := by simp [g, line, chord]
  have hOne : g 1 = 0 := by simp [g, line, chord]
  have hVal : g b < 0 := by
    have hProduct : b * (1 - b) ≤ 1 := by nlinarith only [sq_nonneg b, hB.2]
    have hBounds := mul_le_mul_of_nonneg_left hProduct hδ.le
    dsimp only [g, δ] at *
    linarith only [hGap, hBounds]
  obtain ⟨s, hs, hMin⟩ := isCompact_Icc.exists_isMinOn
    ⟨0, le_rfl, zero_le_one⟩ hg
  have hsNeg : g s < 0 := (hMin hB).trans_lt hVal
  have hsZero : s ≠ 0 := by
    intro h
    rw [h, hZero] at hsNeg
    exact (lt_irrefl _ hsNeg)
  have hsOne : s ≠ 1 := by
    intro h
    rw [h, hOne] at hsNeg
    exact (lt_irrefl _ hsNeg)
  have hsPos : 0 < s := lt_of_le_of_ne hs.1 hsZero.symm
  have hsLt : s < 1 := lt_of_le_of_ne hs.2 hsOne
  obtain ⟨R, hR, hConcave⟩ := hLocal (line s) (hMem hs)
  have hNear : line ⁻¹' Metric.ball (line s) R ∈ 𝓝 s :=
    hLine.continuousAt (Metric.ball_mem_nhds _ hR)
  obtain ⟨r, hr, hSmall⟩ := Metric.mem_nhds_iff.mp hNear
  let t := min (min s (1 - s)) r / 2
  have hMinPos : 0 < min (min s (1 - s)) r := lt_min (lt_min hsPos (sub_pos.mpr hsLt)) hr
  have ht : 0 < t := half_pos hMinPos
  have hTBound : t ≤ min (min s (1 - s)) r := div_le_self hMinPos.le (by norm_num)
  have hWindow : t ≤ min s (1 - s) := hTBound.trans (min_le_left _ _)
  have ht₀ : t ≤ s := hWindow.trans (min_le_left _ _)
  have ht₁ : t ≤ 1 - s := hWindow.trans (min_le_right _ _)
  have htr : t < r := by
    dsimp only [t]
    linarith only [min_le_right (min s (1 - s)) r, hr]
  have hMinus : s - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hPlus : s + t ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hLeft : line (s - t) ∈ U ∩ Metric.ball (line s) R := by
    refine ⟨hMem hMinus, hSmall ?_⟩
    rw [Metric.mem_ball, Real.dist_eq]
    rw [show s - t - s = -t by ring, abs_neg, abs_of_pos ht]
    exact htr
  have hRight : line (s + t) ∈ U ∩ Metric.ball (line s) R := by
    refine ⟨hMem hPlus, hSmall ?_⟩
    rw [Metric.mem_ball, Real.dist_eq]
    rw [show s + t - s = t by ring, abs_of_pos ht]
    exact htr
  have hMid : (1 / 2 : ℝ) • line (s - t) + (1 / 2 : ℝ) • line (s + t) = line s := by
    dsimp only [line]
    module
  have hC := hConcave.2 hLeft hRight (by norm_num : 0 ≤ (1 / 2 : ℝ))
    (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simp only [hMid, smul_eq_mul] at hC
  have hStrict : 0 < δ * t ^ 2 := mul_pos hδ (pow_pos ht 2)
  have hMinLeft : g s ≤ g (s - t) := hMin hMinus
  have hMinRight : g s ≤ g (s + t) := hMin hPlus
  dsimp only [g, chord] at hMinLeft hMinRight
  nlinarith only [hC, hMinLeft, hMinRight, hStrict]

/-- An affine face of a concave function supports the function on the
whole convex domain. Agreement near a single relative point suffices. -/
theorem le_affine_of_concaveOn_of_eq_near {U : Set E} {f : E → ℝ}
    (h : ConcaveOn ℝ U f) (A : E →ᵃ[ℝ] ℝ) {x : E} (hx : x ∈ U)
    {r : ℝ} (hr : 0 < r) (heq : EqOn f A (U ∩ Metric.ball x r)) :
    ∀ y ∈ U, f y ≤ A y := by
  intro y hy
  let z (t : ℝ) : E := (1 - t) • x + t • y
  have hContinuous : Continuous z := by dsimp [z]; fun_prop
  have hZero : z 0 = x := by simp [z]
  have hNear : z ⁻¹' Metric.ball x r ∈ 𝓝 (0 : ℝ) :=
    hContinuous.continuousAt (by simpa only [hZero] using Metric.ball_mem_nhds x hr)
  obtain ⟨d, hd, hSmall⟩ := Metric.mem_nhds_iff.mp hNear
  let t := min (1 : ℝ) d / 2
  have hMinPos : 0 < min (1 : ℝ) d := lt_min zero_lt_one hd
  have ht : 0 < t := half_pos hMinPos
  have hTBound : t ≤ min (1 : ℝ) d := div_le_self hMinPos.le (by norm_num)
  have ht₁ : t ≤ 1 := hTBound.trans (min_le_left _ _)
  have htd : t < d := by
    dsimp only [t]
    linarith only [min_le_right (1 : ℝ) d, hd]
  have hMem : z t ∈ U := h.1 hx hy (sub_nonneg.mpr ht₁) ht.le (sub_add_cancel 1 t)
  have hClose : z t ∈ Metric.ball x r := hSmall (by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht] using htd)
  have hX : f x = A x := heq ⟨hx, Metric.mem_ball_self hr⟩
  have hZ : f (z t) = A (z t) := heq ⟨hMem, hClose⟩
  have hC : (1 - t) * f x + t * f y ≤ f (z t) :=
    h.2 hx hy (sub_nonneg.mpr ht₁) ht.le (sub_add_cancel 1 t)
  have hA : A (z t) = (1 - t) * A x + t * A y := by
    simpa only [AffineMap.lineMap_apply_module, smul_eq_mul, z] using A.apply_lineMap x y t
  rw [hX, hZ, hA] at hC
  apply le_of_mul_le_mul_left _ ht
  linarith only [hC]

end WP.Geometry
