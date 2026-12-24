import Papers.WP.Proof.AlgebraicGeometry.ActualStablePowerUnitTest
import Papers.WP.Proof.AlgebraicGeometry.ActualReductionGaussTest
import Papers.WP.Proof.AlgebraicGeometry.ActualValuationLogarithmicTransition

/-! A Gauss valuation at a nonzero special coefficient rules out a nonzero reduction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.ValuedPower

open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic
open WP.AlgebraicGeometry.MarkedCurves.ValuedLogarithmic
open IsLocalRing

variable {V K : Type} [CommRing V] [IsDomain V] [ValuationRing V] [Field K]
    [Algebra V K] [IsFractionRing V K] [IsAlgClosed K] {g n : ℕ}
    (F G : StableMarkedCurveFamily (Spec (CommRingCat.of V)) g n)

local notation "frames" => actualStableLogarithmicFiniteFrames_arbitraryBase
local notation "t" => Spec.algebraMap V K
local notation "U" => cartesianStableFamily F t
local notation "W" => cartesianStableFamily G t

set_option maxRecDepth 4000 in
-- Comparing the same pullbacks in the original frames and the inherited atlas.
theorem reduction (a : U ≅ W) (d : ℕ) : stablePowerReduction F G a d := by
  apply reduction_of_gauss_test F G a
  intro x y c hc he z C s u hs hs' hu hm i j hi hj hwin hunit
  let f := sourcePoint G t s
  let g' := targetPoint F G t a s
  have h₁ : C.b ⁻¹ᵁ chart G i = ⊤ :=
    Scheme.preimage_eq_top_of_closedPoint_mem C.b (by rw [C.centre]; exact hi)
  have h₂ : u ⁻¹ᵁ chart F j = ⊤ := Scheme.preimage_eq_top_of_closedPoint_mem u hj
  have h₃ : u ⁻¹ᵁ (⊤ ⊓ chart F j) = ⊤ := by rw [top_inf_eq, h₂]
  have hI := inverse_top C.b f hs.symm h₁
  have hJ := inverse_top u g' hm h₂
  have ht := integralTransition F G C a s u hs hu hm
    (chart G) (frames G).frame (frames G).covers (chart F) (frames F).frame (frames F).covers
    i j hi hj hI hJ
  let P := inverseChart (chart F) g'
  let H := inherited (chart F) (frames F).frame g' (bf F G t a s) (frames F).covers
  have hP : iSup P = ⊤ := inverseCover (chart F) g' (frames F).covers
  have hcomp := read_comparison F G t a s P H hP (algebraMap K C.L) hs'
    (pack F x) (pack G y) (algebraMap V K c) he
  have hscl : algebraMap K C.L (algebraMap V K c) =
      algebraMap C.B C.L (algebraMap V C.B c) := by
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  exact contradiction_at_test F G f g' (bg G t s) (bf F G t a s) x y
    (algebraMap K C.L (algebraMap V K c)) hcomp
    i j hI hJ C.b u hs.symm hm hwin h₃ hunit ht (IsFractionRing.injective C.B C.L) hc hscl

end WP.AlgebraicGeometry.MarkedCurves.ValuedPower
