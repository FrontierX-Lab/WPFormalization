import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicCornerSmoothing
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! Differential certificates for the rounded local levels and for joining
compatible signed levels. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Set Filter _root_.Topology
open scoped BigOperators

/-- The rounded equation is a regular level in any genuine smooth local
coordinate system. Its nonzero derivative follows from the transported
unit vertical derivative. -/
theorem roundedCorner_regular_level_in_smooth_coordinates
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ε : ℝ) {F : ℝ × ℝ → E} {G : E → ℝ × ℝ} {p : ℝ × ℝ}
    (hF : DifferentiableAt ℝ F p) (hG : ContDiffAt ℝ (⊤ : ℕ∞) G (F p))
    (hInv : ∀ᶠ q in 𝓝 p, G (F q) = q) :
    let u (x : E) := (G x).2 - roundedCorner ε (G x).1
    ContDiffAt ℝ (⊤ : ℕ∞) u (F p) ∧ fderiv ℝ u (F p) ≠ 0 ∧
      u (F p) = p.2 - roundedCorner ε p.1 := by
  let c (q : ℝ × ℝ) := q.2 - roundedCorner ε q.1
  let u := c ∘ G
  have hc := (roundedCorner_regular_level ε).1
  have hu : ContDiffAt ℝ (⊤ : ℕ∞) u (F p) := hc.contDiffAt.comp (F p) hG
  have hEq : u ∘ F =ᶠ[𝓝 p] c :=
    hInv.mono fun q hq => congrArg c hq
  have hComp := ((hu.differentiableAt (by simp)).hasFDerivAt.comp p hF.hasFDerivAt).fderiv
  refine ⟨hu, ?_, hEq.eq_of_nhds⟩
  intro hZero
  change fderiv ℝ u (F p) = 0 at hZero
  have hDer : fderiv ℝ c p = 0 := by
    rw [← hEq.fderiv_eq, hComp, hZero, ContinuousLinearMap.zero_comp]
  have hv := (roundedCorner_regular_level ε).2 p
  change fderiv ℝ c p (0, 1) = 1 at hv
  rw [hDer] at hv
  simp at hv

/-- The exact arctangent and sum/difference model used to align a corner
has a smooth inverse on its image. Both radial and angular signs are
retained in the formula. -/
theorem aligned_corner_parameter_has_smooth_inverse
    {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (r σ ρ τ : ℝ) (hσ : σ * σ = 1) (hρ : 0 < ρ) (hτ : τ * τ = 1) :
    let F (q : ℝ × ℝ) :=
      let u := r + ρ * Real.arctan ((q.2 + q.1) / 2)
      (σ * u, g u + ρ * Real.arctan (τ * ((q.2 - q.1) / 2)))
    ∃ G : ℝ × ℝ → ℝ × ℝ, ∀ q, G (F q) = q ∧ ContDiffAt ℝ (⊤ : ℕ∞) G (F q) := by
  let F (q : ℝ × ℝ) :=
    let u := r + ρ * Real.arctan ((q.2 + q.1) / 2)
    (σ * u, g u + ρ * Real.arctan (τ * ((q.2 - q.1) / 2)))
  let d (z : ℝ × ℝ) := σ * z.1
  let a (z : ℝ × ℝ) := (d z - r) / ρ
  let b (z : ℝ × ℝ) := (z.2 - g (d z)) / ρ
  let G (z : ℝ × ℝ) := (Real.tan (a z) - τ * Real.tan (b z),
    Real.tan (a z) + τ * Real.tan (b z))
  have hd (q : ℝ × ℝ) : d (F q) = r + ρ * Real.arctan ((q.2 + q.1) / 2) := by
    dsimp [d, F]
    rw [← mul_assoc, hσ, one_mul]
  have ha (q : ℝ × ℝ) : a (F q) = Real.arctan ((q.2 + q.1) / 2) := by
    dsimp only [a]
    rw [hd]
    field_simp
    ring
  have hb (q : ℝ × ℝ) : b (F q) = Real.arctan (τ * ((q.2 - q.1) / 2)) := by
    dsimp only [b]
    rw [hd]
    dsimp [F]
    field_simp
    ring
  have hDs : ContDiff ℝ (⊤ : ℕ∞) d := contDiff_const.mul contDiff_fst
  have hAs : ContDiff ℝ (⊤ : ℕ∞) a := (hDs.sub contDiff_const).div_const _
  have hBs : ContDiff ℝ (⊤ : ℕ∞) b := (contDiff_snd.sub (hg.comp hDs)).div_const _
  refine ⟨G, fun q => ⟨?_, ?_⟩⟩
  · dsimp only [G]
    rw [ha, hb, Real.tan_arctan, Real.tan_arctan, ← mul_assoc, hτ, one_mul]
    exact Prod.ext (by ring) (by ring)
  · have haCos : Real.cos (a (F q)) ≠ 0 := by
      rw [ha]
      exact (Real.cos_arctan_pos _).ne'
    have hbCos : Real.cos (b (F q)) ≠ 0 := by
      rw [hb]
      exact (Real.cos_arctan_pos _).ne'
    have hTA : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => Real.tan (a z)) (F q) :=
      (Real.contDiffAt_tan.mpr haCos).comp (F q) hAs.contDiffAt
    have hTB : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => τ * Real.tan (b z)) (F q) :=
      contDiffAt_const.mul ((Real.contDiffAt_tan.mpr hbCos).comp (F q) hBs.contDiffAt)
    exact (hTA.sub hTB).prodMk (hTA.add hTB)

/-- Smooth nonnegative weights preserve regularity of a common signed
level when the active local differentials share a positive direction.
Zero weights contribute neither a value nor a derivative. -/
theorem weighted_signed_levels_regular
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (w f : ι → E → ℝ) (x v : E)
    (hwSmooth : ∀ i ∈ s, ContDiffAt ℝ (⊤ : ℕ∞) (w i) x)
    (hfSmooth : ∀ i ∈ s, ContDiffAt ℝ (⊤ : ℕ∞) (f i) x)
    (hw : ∀ i ∈ s, ∀ y, 0 ≤ w i y)
    (hCover : ∃ i ∈ s, 0 < w i x)
    (hZero : ∀ i ∈ s, 0 < w i x → f i x = 0)
    (hNormal : ∀ i ∈ s, 0 < w i x → 0 < fderiv ℝ (f i) x v) :
    let F (y : E) := ∑ i ∈ s, w i y * f i y
    ContDiffAt ℝ (⊤ : ℕ∞) F x ∧ F x = 0 ∧ 0 < fderiv ℝ F x v := by
  let F (y : E) := ∑ i ∈ s, w i y * f i y
  have hT (i : ι) (hi : i ∈ s) : w i x * f i x = 0 := by
    rcases (hw i hi x).eq_or_lt with h | h
    · rw [← h, zero_mul]
    · rw [hZero i hi h, mul_zero]
  refine ⟨ContDiffAt.sum (fun i hi => (hwSmooth i hi).mul (hfSmooth i hi)),
    Finset.sum_eq_zero hT, ?_⟩
  have hDer (i : ι) (hi : i ∈ s) :
      fderiv ℝ (fun y => w i y * f i y) x v = w i x * fderiv ℝ (f i) x v := by
    rw [fderiv_fun_mul ((hwSmooth i hi).differentiableAt (by simp))
      ((hfSmooth i hi).differentiableAt (by simp))]
    rcases (hw i hi x).eq_or_lt with h | h
    · have hMin : IsLocalMin (w i) x :=
        Filter.Eventually.of_forall (fun y => by rw [← h]; exact hw i hi y)
      rw [hMin.fderiv_eq_zero]
      simp only [smul_zero, add_zero, smul_apply, smul_eq_mul]
    · simp only [hZero i hi h, zero_smul, add_zero, smul_apply, smul_eq_mul]
  change 0 < fderiv ℝ (fun y => ∑ i ∈ s, w i y * f i y) x v
  rw [fderiv_fun_sum (fun i hi =>
    ((hwSmooth i hi).mul (hfSmooth i hi)).differentiableAt (by simp))]
  simp only [sum_apply]
  rw [Finset.sum_congr rfl hDer]
  apply Finset.sum_pos'
  · intro i hi
    rcases (hw i hi x).eq_or_lt with h | h
    · rw [← h, zero_mul]
    · exact (mul_pos h (hNormal i hi h)).le
  · obtain ⟨i, hi, h⟩ := hCover
    exact ⟨i, hi, mul_pos h (hNormal i hi h)⟩

end WP.Spectral.RelativeGeodesic
