import Papers.WP.Proof.Geometry.ActualRescaledRayDensity
import Papers.WP.Proof.Geometry.ActualVerticalRayCrossing
import Mathlib.Tactic.Group

/-! A returning vertical geodesic on a nonelementary quotient that
never intersects itself is exceptional for the actual length measure
on the horizontal coordinate. The proof does not count simple words. -/

noncomputable section
set_option autoImplicit false

namespace WP.Geometry.HyperbolicGaps

open Filter Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups Topology

variable (Γ : Subgroup SL(2, ℝ))

/-- The vertical ray returns to a fixed compact subset after applying
actual deck transformations, at heights tending to zero. -/
def returnsToCompact (x : ℝ) : Prop :=
  ∃ (K : Set ℍ), IsCompact K ∧ ∃ z : ℕ → ℍ, (∀ n, (z n).re = x) ∧
    Tendsto (fun n => (z n).im) atTop (𝓝 0) ∧ ∀ n, ∃ g ∈ Γ, g • z n ∈ K

/-- The projection of the whole vertical geodesic is injective. -/
def verticalInjective (x : ℝ) : Prop :=
  ∀ g ∈ Γ, ∀ z : ℍ, z.re = x → (g • z).re = x → g • z = z

/-- In every frame there is a deck transformation moving the initial
endpoint of the vertical line, with nonzero trace. -/
def movesEachHeading : Prop :=
  ∀ F : SL(2, ℝ), ∃ A ∈ Γ, (F⁻¹ * A * F) 1 0 ≠ 0 ∧ Matrix.trace (F⁻¹ * A * F).val ≠ 0

private theorem unframe_crossing [IsCancelSMul Γ ℍ] {A g : SL(2, ℝ)}
    (hA : A ∈ Γ) (hA₁ : A ≠ 1) (hg : g ∈ Γ) (p : ℍ) {u : ℝ}
    (h : crosses ((g * p.toSL2R)⁻¹ * A * (g * p.toSL2R)) u) :
    ¬ verticalInjective Γ (p.re + p.im * u) := by
  intro hi
  obtain ⟨z, hz, hz'⟩ := crosses_intersection h
  let k := g⁻¹ * A * g
  have hk : k ∈ Γ := Γ.mul_mem (Γ.mul_mem (Γ.inv_mem hg) hA) hg
  have hm : k • (p.toSL2R • z) =
      p.toSL2R • (((g * p.toSL2R)⁻¹ * A * (g * p.toSL2R)) • z) := by
    rw [← mul_smul, ← mul_smul]
    congr 1
    unfold k
    group
  have he := hi k hk (p.toSL2R • z) (by rw [vertical_frame_coordinate, hz])
    (by rw [hm, vertical_frame_coordinate, hz'])
  have he' : (⟨k, hk⟩ : Γ) = 1 := IsCancelSMul.eq_one_of_smul
    (show (⟨k, hk⟩ : Γ) • (p.toSL2R • z) = p.toSL2R • z from he)
  have hk' : k = 1 := congrArg Subtype.val he'
  apply hA₁
  calc
    A = g * k * g⁻¹ := by unfold k; group
    _ = 1 := by rw [hk', mul_one, mul_inv_cancel]

private theorem returning_hole [IsCancelSMul Γ ℍ] (hm : movesEachHeading Γ) (x : ℝ)
    (hx : returnsToCompact Γ x) :
    ∃ (b r : ℝ) (y : ℕ → ℝ), 0 < r ∧ (∀ n, 0 < y n) ∧ Tendsto y atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ u ∈ closedBall b r, ¬ verticalInjective Γ (x + y n * u) := by
  classical
  obtain ⟨K, hK, z, hz, hlim, hr⟩ := hx
  choose g hg hgz using hr
  let B (n : ℕ) := g n * (z n).toSL2R
  have hc := (isProperMap_iff_isCompact_preimage.mp UpperHalfPlane.isProperMap_smul_I).2 hK
  have hB (n : ℕ) : B n ∈ (fun F : SL(2, ℝ) => F • UpperHalfPlane.I) ⁻¹' K := by
    change (g n * (z n).toSL2R) • UpperHalfPlane.I ∈ K
    rw [mul_smul, UpperHalfPlane.toSL2R_smul_I]
    exact hgz n
  let : FirstCountableTopology (Matrix (Fin 2) (Fin 2) ℝ) :=
    inferInstanceAs (FirstCountableTopology (Fin 2 → Fin 2 → ℝ))
  have hEmbed : Topology.IsEmbedding ((↑) : SL(2, ℝ) → Matrix (Fin 2) (Fin 2) ℝ) :=
    Matrix.SpecialLinearGroup.isClosedEmbedding_val.isEmbedding
  let : FirstCountableTopology SL(2, ℝ) := hEmbed.firstCountableTopology
  obtain ⟨F, _, φ, hφ, hsub⟩ := hc.tendsto_subseq hB
  obtain ⟨A, hA, ha, ht⟩ := hm F
  have hA₁ : A ≠ 1 := by
    intro he
    apply ha
    rw [he, mul_one, inv_mul_cancel]
    simp
  have hconv : Tendsto (fun i => (B (φ i))⁻¹ * A * B (φ i))
      atTop (𝓝 (F⁻¹ * A * F)) := (hsub.inv.mul tendsto_const_nhds).mul hsub
  obtain ⟨b, r, hr, he⟩ := crossing_interval ha ht hconv
  refine ⟨b, r, fun i => (z (φ i)).im, hr, fun _ => UpperHalfPlane.im_pos _,
    hlim.comp hφ.tendsto_atTop, ?_⟩
  filter_upwards [he] with i hi
  intro u hu
  rw [← hz (φ i)]
  exact unframe_crossing Γ hA hA₁ (hg (φ i)) (z (φ i)) (hi u hu)

/-- The exceptional returning simple rays have zero horizontal length.
The compact return set can depend on the ray, and the height sequence
and the translating deck transformations may be chosen pointwise. -/
theorem recurrent_vertical_injective_null [IsCancelSMul Γ ℍ] (hm : movesEachHeading Γ) :
    volume {x | returnsToCompact Γ x ∧ verticalInjective Γ x} = 0 := by
  refine volume_zero_of_rescaled_holes _ fun x hx => ?_
  obtain ⟨b, r, y, hr, hy, hl, hh⟩ := returning_hole Γ hm x hx.1
  refine ⟨b, r, y, hr, hy, hl, ?_⟩
  filter_upwards [hh] with n hn
  exact fun u hu h => hn u hu h.2

end WP.Geometry.HyperbolicGaps
