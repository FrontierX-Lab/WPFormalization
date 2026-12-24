import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDelignePassageBoundBranch
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneGaugeFrequently
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneWindowBound
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointExciseSupport
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointExciseBound

/-! At least one reading stays bounded frequently within a punctured disk. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Fibre

open Tail SepTree.Cutting

open Metric

variable {hr : 2 < 2 * g + n} {P : Pieces Y d} {Q : Pieces Z e}
    {F : Projection (stableSystem hr) Q P} {C : StableMarkedCurveFamily k g n}

namespace Passage

theorem frequently_nonzero {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) r) :
    ∃ᶠ w in 𝓝 z, w ∈ closedBall (0 : ℂ) r ∧ w ≠ 0 := by
  by_cases h : z = 0
  · subst z
    have h₀ : ∀ᶠ w in 𝓝[≠] (0 : ℂ), w ∈ closedBall (0 : ℂ) r ∧ w ≠ 0 := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ hr), self_mem_nhdsWithin]
        with w hw hn
      exact ⟨hw,hn⟩
    exact h₀.frequently.filter_mono nhdsWithin_le_nhds
  exact fun hu => hu.self_of_nhds ⟨hz,h⟩

theorem paired_guards {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) r)
    {both A B : Prop} {c : ℝ} {f g : ℂ → ℝ}
    (h : ∀ᶠ w in 𝓝 z, w ∈ closedBall (0 : ℂ) r → w ≠ 0 → BoundedPair both c (f w) (g w))
    (ha : (∃ᶠ w in 𝓝 z, w ∈ closedBall (0 : ℂ) r ∧ w ≠ 0 ∧ ‖f w‖ < c) → A)
    (hb : (∃ᶠ w in 𝓝 z, w ∈ closedBall (0 : ℂ) r ∧ w ≠ 0 ∧ ‖g w‖ < c) → B) :
    (A ∨ B) ∧ (both → A ∧ B) := by
  have hh := (frequently_nonzero hr hz).and_eventually h
  constructor
  · by_cases hf : ∃ᶠ w in 𝓝 z, w ∈ closedBall (0 : ℂ) r ∧ w ≠ 0 ∧ ‖f w‖ < c
    · exact Or.inl (ha hf)
    apply Or.inr
    apply hb
    exact (hh.and_eventually (not_frequently.mp hf)).mono fun w hw =>
      ⟨hw.1.1.1, hw.1.1.2, (hw.1.2 hw.1.1.1 hw.1.1.2).1.resolve_left
        (fun h' => hw.2 ⟨hw.1.1.1,hw.1.1.2,h'⟩)⟩
  intro ht
  exact ⟨ha (hh.mono fun w hw => ⟨hw.1.1,hw.1.2,((hw.2 hw.1.1 hw.1.2).2 ht).1⟩),
    hb (hh.mono fun w hw => ⟨hw.1.1,hw.1.2,((hw.2 hw.1.1 hw.1.2).2 ht).2⟩)⟩

end Passage
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
