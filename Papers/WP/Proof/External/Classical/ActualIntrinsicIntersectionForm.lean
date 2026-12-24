import Papers.WP.Proof.External.Classical.ActualDiagonalLeadingPower

/-! The intrinsic mixed degrees are coefficients of the leading form.
Dilation in one coordinate computes the corresponding scaled pure degree. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.NefFoundations

open NativeCuts


namespace GradedSections

variable {K ι : Type} [Field K]

open WP.Geometry.ModuleHomSheaf.LineFrame
open WP.Geometry.ModuleHomSheaf.UnitPullback
open Bivariate
variable {W T : Scheme.{0}} {P F G H : W.Modules} {U : W.Opens}
  {q : W ⟶ Spec (CommRingCat.of K)}


open Filter
local notation "R₂" => MvPolynomial Bool ℝ
local notation "X₁" => MvPolynomial.X (R := ℝ) false
local notation "X₂" => MvPolynomial.X (R := ℝ) true

def intrinsic (q : W ⟶ Spec (CommRingCat.of K)) (L M : W.Modules) : R₂ →ₗ[ℝ] ℝ :=
  linear fun x y => (mixedDegree q L M x y : ℝ)

variable {A L M : W.Modules} {d : ℕ}

theorem intrinsic_monomial (q : W ⟶ Spec (CommRingCat.of K)) (L M : W.Modules) (x y : ℕ) :
    intrinsic q L M (X₁ ^ x * X₂ ^ y) = mixedDegree q L M x y :=
  linear_monomial _ _ _

theorem intrinsic_axis (q : W ⟶ Spec (CommRingCat.of K)) (L M : W.Modules) (a d : ℕ) :
    intrinsic q L M (slope a 0 ^ d) = (a : ℝ) ^ d * mixedDegree q L M d 0 := by
  rw [← intrinsic_monomial q L M d 0]
  simp [slope, smul_pow]

variable [CharZero K] [IsAlgClosed K] [Uncountable K] [IsProper q] [IsIntegral W]
    (ha : HasGeneratedCharts q A) (hl : HasGeneratedCharts q L) (hm : HasGeneratedCharts q M)
    (hw : topologicalKrullDim W ≤ ↑d)

include ha hl hm hw

theorem intrinsic_table :
    LeadingTable (ranks q (lineDual A) L M) d (intrinsic q L M) := by
  intro x y hxy p r
  rw [intrinsic_monomial]
  exact mixedDegree_ranks ha hl hm hw hxy p r

theorem intrinsic_diagonal (a b : ℕ) :
    ∀ᶠ n : ℕ in atTop, diff (diagonalRanks a b (ranks q (lineDual A) L M n)) d 0 =
      intrinsic q L M (slope a b ^ d) :=
  (intrinsic_table ha hl hm hw).diagonal a b


end GradedSections
end WP.NefFoundations
