import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeDescentFirst
import Batteries.Tactic.OpenPrivate

/-! The uniform mark can be restricted to labels far from the test
height. Each near label rules out only a short interval of indices. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped unitInterval Topology

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint

open private level_card from
  Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeStarLevels

variable (n : ℕ) (y : Input n)

def offsetLabel (j : ℕ) : ℝ :=
  ((rootSteps n y : ℝ) - stepDist n y y.2.1 none) / stride (rootSteps n y) j

def remoteFailure (A : ℝ) (k j B i : ℕ) (n : ℕ) (y : Input n) : Prop :=
  let d := graphD n y (readVertex n y 0) none
  (2 * A)⁻¹ ≤ d ∧ d ≤ 2 * A ∧ (3 / 2) ^ j < |offsetLabel n y j - ((i : ℝ) + 1)| ∧
    ∃ γ, firstRoute n y γ ∧ i ∈ descentExceptions n y γ k j B

open _root_.Classical in
def remoteIndices (A : ℝ) (k j B : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ j)).filter fun i => remoteFailure A k j B i n y

theorem exception_budget {A : ℝ} {k j B : ℕ} {γ : ℕ → y.1.Point}
    (h₀ : (2 * A)⁻¹ ≤ graphD n y (readVertex n y 0) none)
    (h₁ : graphD n y (readVertex n y 0) none ≤ 2 * A)
    (hr : firstRoute n y γ) :
    ((descentExceptions n y γ k j B).card : ℝ) ≤
      (remoteIndices n y A k j B).card + (2 * (3 / 2) ^ j + 1) := by
  classical
  let F := descentExceptions n y γ k j B
  let S := remoteIndices n y A k j B
  have h (i : ℕ) (hi : i ∈ F \ S) :
      |offsetLabel n y j - ((i : ℝ) + 1)| ≤ (3 / 2) ^ j := by
    obtain ⟨hm, hs⟩ := Finset.mem_sdiff.mp hi
    by_contra! he
    apply hs
    have hu := (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hu.trans_le (Nat.sub_le _ _)),
      h₀, h₁, he, γ, hr, hm⟩
  have hcard := level_card (F \ S) _ _ (by positivity) h
  have hu : F ⊆ S ∪ (F \ S) := by
    intro i hi
    by_cases h' : i ∈ S
    · exact Finset.mem_union_left _ h'
    exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hi, h'⟩)
  have hh : (F.card : ℝ) ≤ S.card + ((F \ S).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hu).trans (Finset.card_union_le _ _)
  exact hh.trans (add_le_add_right hcard _)

theorem failure_budget {A : ℝ} {k j B : ℕ} {τ : ℝ} (hτ : 3 / 2 ≤ τ)
    (h : ¬descentMesh n y A k j B (5 * τ ^ j)) :
    τ ^ j ≤ ((remoteIndices n y A k j B).card : ℝ) := by
  obtain ⟨γ, hγ⟩ := exists_firstRoute n y
  by_contra! he
  apply h
  intro h₀ h₁
  refine ⟨γ, firstRoute_route n y hγ, ?_⟩
  have ht := pow_le_pow_left₀ (by norm_num) hτ j
  have ht' : 1 ≤ τ ^ j := one_le_pow₀ (by linarith)
  linarith only [ht, ht', he, exception_budget n y (k := k) (j := j) (B := B) h₀ h₁ hγ]

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
