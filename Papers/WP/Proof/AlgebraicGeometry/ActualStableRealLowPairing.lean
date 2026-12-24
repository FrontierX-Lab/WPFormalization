import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealFourPointExtension
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealOnePointExtension
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealTrinionBracket

/-! Integration on the full stable range in dimensions zero and one. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
open WP.Geometry.Prestable TopologicalSpace
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal

open StableMarkedFamilyOver
local notation "K" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ}

open ComplexEtale WP.Geometry.Cohomology
variable (hr : 2 < 2 * g + n)

include hr in
theorem low_valuative (h : WP.dimension g n ≤ 1) : Valuative g n := by
  unfold WP.dimension at h
  have ht : g = 0 ∧ n = 3 ∨ g = 0 ∧ n = 4 ∨ g = 1 ∧ n = 1 := by omega
  rcases ht with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact trinion_valuative
  · exact four_valuative
  · exact elliptic_valuative

variable (hd : WP.dimension g n ≤ 1)

def lowPair (hd : WP.dimension g n ≤ 1) : Top hr →ₗ[ℝ] ℝ :=
  fundamental hr (low_valuative hr hd)

def lowIntegral (hd : WP.dimension g n ≤ 1) : Carrier hr →ₗ[ℝ] ℝ :=
  integrate hr (low_valuative hr hd)

def lowPsiDegree (hd : WP.dimension g n ≤ 1) (i : Fin n) : ℝ :=
  lowIntegral hr hd (marked hr i)

theorem low_pair_independent {N : ℕ}
    (U : (pieces (families hr) (WP.dimension g n)).FiniteCover N) :
    lowPair hr hd =
      U.pair ((pieces (families hr) (WP.dimension g n)).pairs (atlas hr) hr) := by
  let P := pieces (families hr) (WP.dimension g n)
  let R := P.pairs (atlas hr) hr
  let _ := compact_of_valuative hr P (low_valuative hr hd)
  exact U.pair_eq R (Pieces.compactCover R)


end WP.AlgebraicGeometry.MarkedCurves.StableReal
