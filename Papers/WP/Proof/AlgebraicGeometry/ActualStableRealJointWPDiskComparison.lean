import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDiskMinimum
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneSliceGerm

/-! The compact minimum argument also applies throughout a neighbourhood of the base point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter Metric
open scoped ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
namespace Physical.Liouville

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Relative
local notation "Z₀" => (ver E 1, ver E Complex.I)

variable {ι : Type} [Finite ι] {f g : ι → E × ℂ → ℝ} {x : E}

theorem disk_comparison (r : ι → ℝ) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hg : ∀ i, ContDiff ℝ ∞ (g i))
    (h : ∀ i, ∀ z ∈ closedBall (0 : ℂ) (r i), ∀ᶠ p in 𝓝 (x, z),
      Equation Z₀ (asComplex (f i)) p ∧ Equation Z₀ (asComplex (g i)) p ∧
      ∃ j, ∃ w ∈ ball (0 : ℂ) (r j), f i p - g i p = f j (p.1, w) - g j (p.1, w)) :
    ∀ᶠ y in 𝓝 x, ∀ i, ∀ z ∈ closedBall (0 : ℂ) (r i), f i (y, z) = g i (y, z) := by
  have ha : ∀ᶠ y in 𝓝 x, ∀ i, ∀ z ∈ closedBall (0 : ℂ) (r i),
      Equation Z₀ (asComplex (f i)) (y, z) ∧ Equation Z₀ (asComplex (g i)) (y, z) ∧
      ∃ j, ∃ w ∈ ball (0 : ℂ) (r j), f i (y, z) - g i (y, z) = f j (y, w) - g j (y, w) := by
    apply eventually_all.mpr
    intro i
    filter_upwards [ComplexEtale.Forget.Fibre.System.compact_germ
      (isCompact_closedBall _ _) (h i)] with y hy
    exact fun z hz => (hy z hz).self_of_nhds
  filter_upwards [ha] with y hy
  intro i z hz
  refine le_antisymm (sub_nonneg.mp (disk_minimum r hg hf ?_ i hz))
    (sub_nonneg.mp (disk_minimum r hf hg hy i hz))
  intro j w hw
  obtain ⟨h₁, h₂, l, t, ht, he⟩ := hy j w hw
  refine ⟨h₂, h₁, l, t, ht, ?_⟩
  exact (neg_sub _ _).symm.trans ((congrArg Neg.neg he).trans (neg_sub _ _))

end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
