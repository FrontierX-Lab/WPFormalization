import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.CLGFinitePhysicalWindowDensity
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.CLGOriginalLifetimePair
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.CLGPhysicalLifetimeDensitySplice

/-! The printed density identity on the actual finite and plane lifetime
triplets in Curien–Le Gall, Proposition 3. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set MeasureTheory
open scoped NNReal ENNReal

namespace WP.V5.Brownian.TangentCoding

open WP.V5.Brownian.Classical

/-- The actual excursion and plane lifetime triplets satisfy the printed
Radon–Nikodym identity for the prescribed two physical windows. -/
theorem actual_clgLifetimeTripletDensity (hEscape : ClassicalRadialWienerEscapes) :
    ClassicalCLGLifetimeTripletDensity hEscape := by
  intro Λ a b hΛ ha hb hab
  obtain ⟨a₀, rfl⟩ : ∃ u : ℝ≥0, (u:ℝ) = a :=
    ⟨a.toNNReal, Real.coe_toNNReal a ha.le⟩
  obtain ⟨b₀, rfl⟩ : ∃ u : ℝ≥0, (u:ℝ) = b :=
    ⟨b.toNNReal, Real.coe_toNNReal b hb.le⟩
  let s := (Λ^4-((a₀:ℝ)+(b₀:ℝ))).toNNReal
  have hsR : 0 < Λ^4-((a₀:ℝ)+(b₀:ℝ)) := sub_pos.mpr hab
  have hsTime : (s:ℝ) = Λ^4-((a₀:ℝ)+(b₀:ℝ)) := Real.coe_toNNReal _ hsR.le
  have hs : 0 < s := by
    have h : 0 < (s:ℝ) := hsTime.symm ▸ hsR
    exact_mod_cast h
  have ha₀ : 0 < a₀ := by exact_mod_cast ha
  have hb₀ : 0 < b₀ := by exact_mod_cast hb
  have hT : a₀+s+b₀ = (Λ^4).toNNReal := by
    apply NNReal.eq
    rw [NNReal.coe_add, NNReal.coe_add, hsTime, Real.coe_toNNReal _ (pow_pos hΛ 4).le]
    ring
  exact clgFiniteLifetimeReadout_eq_plane_withDensity_of_exteriorMinimum_law
    hEscape Λ hΛ a₀ s b₀ ha₀ hs hb₀ hT
    (clgFiniteLifetimeReadout_exteriorMinimum_law Λ hΛ a₀ s b₀ ha₀ hs hb₀ hT)

end WP.V5.Brownian.TangentCoding
