import Papers.WP.Proof.Local.WordGraphBorel.TranslatedAxis
import Papers.WP.Proof.Local.ParabolicCut.CutRepresentatives
import Papers.WP.Proof.Local.FullWindowGroups.ActualWindows

/-! The translate of one true waist seen in a bounded lifted region can
be recognized from a bounded deck window. The conjugator is shortened
using the actual period of the same waist. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.V5.Local.WordGraphBorel WP.V5.Local.ParabolicCut WP.V5.Local.WindowGroup

/-- Two points of the same axis can be matched to within one actual period
by a deck power. Changing the conjugator by that power preserves its axis
translate. The window bound uses the original hyperbolic metric. -/
theorem mem_translatedAxis_iff_window (Γ : SurfaceGroup) (a : PSL2)
    (haΓ : a ∈ Γ.val.group) (f : ℝ → ℍ) (hf : Isometry f)
    (P : ℝ) (hP : 0 < P) (hTrans : ∀ t, a • f t = f (t + P))
    (R₀ R : ℝ) (x z : ℍ) (hx : x ∈ axisSet a)
    (hxR : dist UpperHalfPlane.I x ≤ R₀) (hzR : dist UpperHalfPlane.I z ≤ R) :
    z ∈ translatedAxis Γ a ↔
      ∃ g : PSL2, g ∈ Γ.val.group ∧ g ∈ window (R₀ + R + P) ∧ g⁻¹ • z ∈ axisSet a := by
  have hAxis := axisSet_eq_range a f hf P hP hTrans
  constructor
  · intro hz
    obtain ⟨b, y, hy, hEq⟩ := mem_iUnion.mp hz
    rw [hAxis] at hx hy
    obtain ⟨t, rfl⟩ := hx
    obtain ⟨s, rfl⟩ := hy
    let n : ℤ := ⌊(s - t) / P⌋
    let g := (b : PSL2) * a ^ n
    have h₁ : (n : ℝ) * P ≤ s - t := by
      rw [← le_div_iff₀ hP]
      exact Int.floor_le _
    have h₂ : s - t < ((n : ℝ) + 1) * P := by
      rw [← div_lt_iff₀ hP]
      exact Int.lt_floor_add_one _
    have hAct : g • f t = (b : PSL2) • f (t + n * P) := by
      dsimp only [g]
      rw [mul_smul, psl_zpow_smul_axis a f P hTrans]
    have hDist : dist z (g • f t) ≤ P := by
      rw [← hEq, hAct, (isometry_smul ℍ (b : PSL2)).dist_eq, hf.dist_eq,
        Real.dist_eq, abs_of_nonneg (by linarith only [h₁] : 0 ≤ s - (t + n * P))]
      linarith only [h₂]
    have hWindow : g ∈ window (R₀ + R + P) := by
      change dist UpperHalfPlane.I (g • UpperHalfPlane.I) ≤ R₀ + R + P
      have hX : dist (g • f t) (g • UpperHalfPlane.I) ≤ R₀ := by
        rw [(isometry_smul ℍ g).dist_eq, dist_comm]
        exact hxR
      linarith only [dist_triangle UpperHalfPlane.I z (g • UpperHalfPlane.I),
        dist_triangle z (g • f t) (g • UpperHalfPlane.I), hzR, hDist, hX]
    refine ⟨g, Γ.val.group.mul_mem b.property (Γ.val.group.zpow_mem haΓ n), hWindow, ?_⟩
    dsimp only [g]
    rw [mul_inv_rev, mul_smul, ← hEq, inv_smul_smul,
      ← zpow_neg, psl_zpow_smul_axis a f P hTrans, hAxis]
    exact mem_range_self _
  · rintro ⟨g, hg, _hWindow, hy⟩
    exact mem_iUnion.mpr ⟨⟨g, hg⟩, g⁻¹ • z, hy, smul_inv_smul g z⟩

/-- Actual equality of two bounded deck configurations identifies the
physical translated waist throughout the bounded lifted region, for
every fixed waist whose axis and period fit the given budget. -/
theorem translatedAxis_agrees_of_fullWindow
    {Γ Δ : SurfaceGroup} (n : ℕ) (hWindow : actualFullWindow Γ n = actualFullWindow Δ n)
    (a : PSL2) (haΓ : a ∈ Γ.val.group) (haΔ : a ∈ Δ.val.group)
    (f : ℝ → ℍ) (hf : Isometry f) (P : ℝ) (hP : 0 < P)
    (hTrans : ∀ t, a • f t = f (t + P))
    (R₀ R : ℝ) (x z : ℍ) (hx : x ∈ axisSet a)
    (hxR : dist UpperHalfPlane.I x ≤ R₀) (hzR : dist UpperHalfPlane.I z ≤ R)
    (hBudget : R₀ + R + P ≤ n) :
    z ∈ translatedAxis Γ a ↔ z ∈ translatedAxis Δ a := by
  rw [mem_translatedAxis_iff_window Γ a haΓ f hf P hP hTrans R₀ R x z hx hxR hzR,
    mem_translatedAxis_iff_window Δ a haΔ f hf P hP hTrans R₀ R x z hx hxR hzR]
  have hLocal (g : PSL2) (hg : g ∈ window (R₀ + R + P)) :
      g ∈ Γ.val.group ↔ g ∈ Δ.val.group := by
    have hD : displacement g ≤ n := (show displacement g ≤ R₀ + R + P from hg).trans hBudget
    have hEq : g ∈ (actualFullWindow Γ n).atoms ↔ g ∈ (actualFullWindow Δ n).atoms :=
      hWindow ▸ Iff.rfl
    simpa only [mem_actualFullWindow, hD, and_true] using hEq
  constructor
  · rintro ⟨g, hg, hD, hz⟩
    exact ⟨g, (hLocal g hD).mp hg, hD, hz⟩
  · rintro ⟨g, hg, hD, hz⟩
    exact ⟨g, (hLocal g hD).mpr hg, hD, hz⟩

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
