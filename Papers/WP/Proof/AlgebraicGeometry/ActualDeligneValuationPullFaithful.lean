import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneValuationPullGrade

/-! Injective coefficient extensions detect equality in every stable positive power. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained


open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.ModuleHomSheaf
open WP.Geometry.ModuleHomSheaf.UnitPullback WP.Geometry.ModuleHomSheaf.Pullback
open WP.AlgebraicGeometry.CurveGenus
open ValuedLogarithmic IsLocalRing Opposite
open TensorProduct KaehlerDifferential
open scoped nonZeroDivisors TensorProduct

local notation:max "pt " R:max => Spec (CommRingCat.of R)

namespace Valuation

open ValuedPower ArbitraryLogarithmic
local notation "line" => actualStableCanonicalLogarithmicLine_arbitraryBase
local notation "overLine" => actualStableCanonicalLogarithmicLine_baseChangeIso_arbitraryBase
local notation "frames" => actualStableLogarithmicFiniteFrames_arbitraryBase


variable {R T : Type} [CommRing R] [CommRing T] {g n : ℕ}
    (F : StableMarkedCurveFamily (pt R) g n)
variable [IsLocalRing R] [Algebra ℂ R] [Algebra R T]
    (hi : Function.Injective (algebraMap R T))
    (hr : 2 < 2 * g + n) {d : ℕ} (hd : 2 ≤ d)

local notation "a" => Spec.map (CommRingCat.ofHom (algebraMap R T))

include hi hr hd in
theorem pull_zero (x : ringOf F) (hx : x ∈ actualStablePowerPiece F d)
    (he : pull F a x = 0) : x = 0 := by
  obtain ⟨r,⟨v⟩⟩ := local_basis F hr hd
  rw [← v.span] at hx
  obtain ⟨b,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R (v := v.val)).mp hx
  have hv := (v.specialize a hr hd).independent
  have hb : ∀ i, algebraMap R T (b i) = 0 := by
    apply Fintype.linearIndependent_iff.mp hv (fun i => algebraMap R T (b i))
    rw [← he, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [SectionBasis.specialize_val, Algebra.smul_def, Algebra.smul_def, map_mul,
      pull_algebraMap F (algebraMap R T)]
  apply Finset.sum_eq_zero
  intro i _
  rw [show b i = 0 from hi ((hb i).trans (map_zero _).symm),zero_smul]

include hi hr hd in
theorem pull_equal (x y : ringOf F) (hx : x ∈ actualStablePowerPiece F d)
    (hy : y ∈ actualStablePowerPiece F d)
    (he : pull F a x = pull F a y) : x = y :=
  sub_eq_zero.mp (pull_zero F hi hr hd _ (Submodule.sub_mem _ hx hy)
    (by rw [map_sub,he,sub_self]))

end Valuation

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
