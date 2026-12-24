import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneDisplayAtlas

/-! Radius changes for regularization at the original divisor. The
complementary field is the one differentiated in the expression for
the height. Its residual vanishes near the original divisor. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

open WP.AlgebraicGeometry.MarkedCurves.Deligne
open WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol


namespace FibreIntegral.Relative


open MeasureTheory

namespace Density

variable {ι κ : Type} [Fintype ι] [Fintype κ]


namespace Slice

variable (L : Slice ι) (g : ι → ℂ → ℝ) (hg : ∀ i, Continuous (g i))

def replace : Slice ι := {L with second := g, continuous := hg}

theorem shrink (h : ∀ i z, L.cover.wt i z ≠ 0 → L.residual i z ≠ 0 → g i z = L.second i z) :
    (replace L g hg).height = L.height := by
  apply Finset.sum_congr rfl
  intro i _
  apply integral_congr_ae
  filter_upwards with z
  change L.cover.wt i z * (L.first i z * L.omega i z + g i z * L.residual i z) =
    L.cover.wt i z * (L.first i z * L.omega i z + L.second i z * L.residual i z)
  by_cases hw : L.cover.wt i z = 0
  · simp [hw]
  by_cases hr : L.residual i z = 0
  · simp [hr]
  rw [h i z hw hr]

theorem disjoint (D : ι → Set ℂ)
    (hD : ∀ i z, L.cover.wt i z ≠ 0 → z ∈ D i → L.residual i z = 0)
    (he : ∀ i z, L.cover.wt i z ≠ 0 → z ∉ D i → g i z = L.second i z) :
    (replace L g hg).height = L.height :=
  shrink L g hg fun i z hw hr => he i z hw (mt (hD i z hw) hr)

end Slice

inductive Resize (L : Slice ι) (U : Slice κ) : Prop
  | same (H : Match L U)
  | shrink (g : ι → ℂ → ℝ) (hg : ∀ i, Continuous (g i))
      (h : ∀ i z, L.cover.wt i z ≠ 0 → L.residual i z ≠ 0 → g i z = L.second i z)
      (H : Match (L.replace g hg) U)

theorem Resize.equal {L : Slice ι} {U : Slice κ} (h : Resize L U) :
    L.height = U.height := by
  cases h with
  | same H => exact H.equal
  | shrink g hg h H => exact (L.shrink g hg h).symm.trans H.equal

end Density

end FibreIntegral.Relative

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
