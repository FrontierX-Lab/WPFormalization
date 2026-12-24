import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneValuationAlignment

/-! Remove denominators using sections independent on the special fibre. -/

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

open ArbitraryLogarithmic

variable {V K : Type} [CommRing V] [IsDomain V] [ValuationRing V] [Field K]
    [Algebra V K] [IsFractionRing V K] {g n d r : ℕ}
    (G : StableMarkedCurveFamily (pt V) g n)

local notation "t" => Spec.algebraMap V K
local notation "w" => Spec.algebraMap V (ResidueField V)
local notation "W" => cartesianStableFamily G (Spec.algebraMap V K)

omit [IsDomain V] [ValuationRing V] in
private theorem sum_mem (v : Fin r → ringOf G) (hv : ∀ i, v i ∈ actualStablePowerPiece G d)
    (b : Fin r → V) :
    ∑ i, b i • v i ∈ actualStablePowerPiece G d :=
  Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hv i)

omit [IsDomain V] [ValuationRing V] in
private theorem pull_sum {T : Type} [CommRing T] [Algebra V T]
    (v : Fin r → ringOf G) (b : Fin r → V) :
    pull G (Spec.algebraMap V T) (∑ i, b i • v i) =
      ∑ i, algebraMap V T (b i) • pull G (Spec.algebraMap V T) (v i) := by
  unfold Spec.algebraMap
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def,Algebra.smul_def,map_mul,pull_algebraMap G (algebraMap V T) (b i)]

theorem integral_of_reduction (v : Fin r → ringOf G)
    (hv : ∀ i, v i ∈ actualStablePowerPiece G d)
    (hi : LinearIndependent (ResidueField V) (fun i => pull G w (v i)))
    (z : ringOf W) (hz : z ∈ Submodule.span K (Set.range (fun i => pull G t (v i))))
    (h : ∀ y ∈ actualStablePowerPiece G d, ∀ a ∈ maximalIdeal V,
      pull G t y = algebraMap V K a • z → pull G w y = 0) :
    ∃ y ∈ actualStablePowerPiece G d, pull G t y = z := by
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hz
  have hzero (a : V) (ha : a ∈ maximalIdeal V) (_ : a ≠ 0) (b : Fin r → V)
      (hb : ∀ i, algebraMap V K (b i) = algebraMap V K a * c i) :
      ∑ i, algebraMap V (ResidueField V) (b i) • pull G w (v i) = 0 := by
    rw [← pull_sum G v b]
    apply h _ (sum_mem G v hv b) _ ha
    rw [pull_sum,← hc, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hb,mul_smul]
  obtain ⟨b,hb⟩ := actualValuationColumn_integral (algebraMap V (ResidueField V))
    (fun i => pull G w (v i)) hi c hzero
  refine ⟨_,sum_mem G v hv b,?_⟩
  rw [pull_sum,← hc]
  exact Finset.sum_congr rfl fun i _ => by rw [hb]

end Valuation

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
