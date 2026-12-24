import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualCuspSecantChart
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicOriginalAngularMeridian
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicOriginalClosedCyclicMeridians

/-! Choose a transverse meridian in the literal parabolic cyclic quotient. -/

noncomputable section
set_option autoImplicit false

open Function Set Topology
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial.AxisClassification

namespace WP.Spectral.RelativeGeodesic

/-- A contact in the original cyclic quotient is exactly a congruence of
the actual unwrapped horizontal coordinate. -/
theorem actual_cusp_cyclic_meridian_mem_iff
    (γ P : SL(2, ℝ)) (L : ℝ)
    (hForm : inFrame P γ = unipotent L ∨ inFrame P γ = -unipotent L)
    (flip : Bool) (s : ℝ) (z : ℍ) :
    OrbitSurface.projection (Subgroup.zpowers γ) z ∈
      range (fun r : ℝ => OrbitSurface.projection (Subgroup.zpowers γ)
        (P • ambientCuspUpper 0 (r, s))) ↔
    ∃ n : ℤ, (originalCuspSecantChart P flip z).re = s + (n : ℝ) * L := by
  let p := OrbitSurface.projection (Subgroup.zpowers γ)
  let h := parabolicQuotientHomeomorph P γ L hForm
  let e := originalCuspSecantChart P flip
  have hz : h (p z) =
      (((e z).re : AddCircle L), Real.log (P⁻¹ • z).im) := rfl
  have hPoint (r : ℝ) : h (p (P • ambientCuspUpper 0 (r, s))) =
      ((s : AddCircle L), -r) := by
    change (((P⁻¹ • (P • ambientCuspUpper 0 (r, s))).re : AddCircle L),
      Real.log (P⁻¹ • (P • ambientCuspUpper 0 (r, s))).im) = _
    simp [Real.log_exp]
  have hCongruence :
      ((e z).re : AddCircle L) = (s : AddCircle L) ↔
        ∃ n : ℤ, (e z).re = s + (n : ℝ) * L := by
    rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨n, by simp only [zsmul_eq_mul] at hn; linarith⟩
    · rintro ⟨n, hn⟩
      exact ⟨n, by rw [zsmul_eq_mul]; linarith⟩
  rw [← hCongruence]
  constructor
  · rintro ⟨r, hr⟩
    have hEq := (hPoint r).symm.trans ((congrArg h hr).trans hz)
    exact (congrArg Prod.fst hEq).symm
  · intro hEq
    refine ⟨-Real.log (P⁻¹ • z).im, h.injective ?_⟩
    rw [hPoint, hz, neg_neg, hEq]

/-- A common actual parabolic meridian has finite transverse contacts on
each original period, avoids its endpoints, and meets its interior. -/
theorem exists_actual_closed_cusp_meridian_with_finite_transverse_contacts
    {ι : Type*} [Countable ι] (γ P : SL(2, ℝ)) (L : ℝ) (hL : 0 < L)
    (hForm : inFrame P γ = unipotent L ∨ inFrame P γ = -unipotent L)
    (flip : Bool) (q : ι → ℝ → ℍ)
    (hq : ∀ i, ContDiff ℝ ∞ (fun t => (q i t : ℂ)))
    (hDeck : ∀ i t, q i (t + 1) = γ • q i t) {a b : ℝ} (hab : a < b) :
    let p := OrbitSurface.projection (Subgroup.zpowers γ)
    let θ (i : ι) (t : ℝ) := (originalCuspSecantChart P flip (q i t)).re
    let ray (s : ℝ) := range (fun r : ℝ => p (P • ambientCuspUpper 0 (r, s)))
    ∃ s ∈ Ioo a b,
      (∀ i (t : ℝ) (n : ℤ), θ i t = s + (n : ℝ) * L → deriv (θ i) t ≠ 0) ∧
      (∀ i, p (q i 0) ∉ ray s ∧ p (q i 1) ∉ ray s) ∧
      ∀ i, (Ico (0 : ℝ) 1 ∩ (p ∘ q i) ⁻¹' ray s).Finite ∧
        ∃ t ∈ Ioo (0 : ℝ) 1, p (q i t) ∈ ray s := by
  let p := OrbitSurface.projection (Subgroup.zpowers γ)
  let θ (i : ι) (t : ℝ) := (originalCuspSecantChart P flip (q i t)).re
  let ray (s : ℝ) := range (fun r : ℝ => p (P • ambientCuspUpper 0 (r, s)))
  have hSmooth (i : ι) : ContDiff ℝ 1 (θ i) := by
    have h := Complex.reCLM.contDiff.comp
      (originalCuspSecantChart_contDiff_curve P flip (q i) (hq i))
    exact h.of_le (by simp)
  have hStep (i : ι) (t : ℝ) : θ i (t + 1) = θ i t + L := by
    change (originalCuspSecantChart P flip (q i (t + 1))).re = _
    rw [hDeck, originalCuspSecantChart_deck_add P γ flip L hForm,
      Complex.add_re, Complex.ofReal_re]
  obtain ⟨s, hs, hTrans, hStart, hFinite⟩ :=
    exists_original_regular_angular_seam θ hSmooth (fun i => θ i 0) hL hab
      (u := (0 : ℝ)) (v := 1)
  have hContact (i : ι) (t : ℝ) : p (q i t) ∈ ray s ↔
      ∃ n : ℤ, θ i t = s + (n : ℝ) * L :=
    actual_cusp_cyclic_meridian_mem_iff γ P L hForm flip s (q i t)
  have hEnd (i : ι) : θ i 1 = θ i 0 + L := by simpa only [zero_add] using hStep i 0
  refine ⟨s, hs, fun i t n => hTrans i n t, ?_, ?_⟩
  · intro i
    constructor
    · intro h
      obtain ⟨n, hn⟩ := (hContact i 0).mp h
      exact hStart i n hn
    · intro h
      obtain ⟨n, hn⟩ := (hContact i 1).mp h
      apply hStart i (n - 1)
      push_cast
      linarith only [hEnd i, hn]
  · intro i
    constructor
    · apply (hFinite i).subset
      rintro t ⟨ht, h⟩
      exact ⟨Ico_subset_Icc_self ht, (hContact i t).mp h⟩
    · obtain ⟨t, ht, n, hn⟩ := exists_crossing_of_positive_original_angular_period
        (θ i) (hSmooth i).continuous hL (hStep i 0) (hStart i)
      exact ⟨t, by simpa only [zero_add] using ht, (hContact i t).mpr ⟨n, hn⟩⟩

end WP.Spectral.RelativeGeodesic
