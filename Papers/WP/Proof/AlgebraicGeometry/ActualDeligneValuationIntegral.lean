import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneValuationPropagation
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneValuationTarget

/-! Integrality of the transition between aligned logarithmic frames. -/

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

variable {V : Type} [CommRing V] [IsDomain V] [ValuationRing V]
    {K : Type} [Field K] [Algebra V K] [IsFractionRing V K] {g m n : ℕ}
    (F : StableMarkedCurveFamily (pt V) g m)
    (G : StableMarkedCurveFamily (pt V) g n)

local notation "t" => Spec.algebraMap V K
local notation "U" => cartesianStableFamily F (Spec.algebraMap V K)
local notation "W" => cartesianStableFamily G (Spec.algebraMap V K)
local notation "p" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable F)
local notation "q" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable G)

variable {x : G.prestable.curve} (C : ActualStableGaussCentre K G x)
    (u : pt C.L ⟶ (cartesianStableFamily F (Spec.algebraMap V K)).prestable.curve)
    (s : pt C.L ⟶ (cartesianStableFamily G (Spec.algebraMap V K)).prestable.curve)
    (v : pt C.B ⟶ F.prestable.curve)
    {D : (pt C.L).Modules}
    (a : (Scheme.Modules.pullback u).obj
      (line (cartesianStableFamily F (Spec.algebraMap V K))) ≅ D)
    (b : (Scheme.Modules.pullback s).obj
      (line (cartesianStableFamily G (Spec.algebraMap V K))) ≅ D)

local notation "fa" => composite (pullback.fst p t) (overLine F t) u a
local notation "gb" => composite (pullback.fst q t) (overLine G t) s b
local notation "f₀" => u ≫ pullback.fst p t
local notation "g₀" => s ≫ pullback.fst q t
local notation "I" => inherited (chart G)
  (ActualStableLogarithmicFiniteFramesArbitraryBase.frame (frames G)) g₀ gb
  (ActualStableLogarithmicFiniteFramesArbitraryBase.covers (frames G))
local notation "J" => inherited (chart F)
  (ActualStableLogarithmicFiniteFramesArbitraryBase.frame (frames F)) f₀ fa
  (ActualStableLogarithmicFiniteFramesArbitraryBase.covers (frames F))

set_option maxHeartbeats 1500000 in
-- Transfer the integral derivative coefficient to the pulled-back source frame.
theorem integral
    [Flat (Spec.algebraMap C.B C.L ≫ v)] [SurjectiveOnStalks (Spec.algebraMap C.B C.L ≫ v)]
    (hf : Spec.algebraMap C.B C.L ≫ v = f₀)
    (hg : Spec.algebraMap C.B C.L ≫ C.b = g₀)
    (hv : v ≫ p = Spec.algebraMap V C.B)
    (i : Fin (frames G).size) (j : Fin (frames F).size)
    (hi : x ∈ chart G i) (hj : v (closedPoint C.B) ∈ chart F j)
    (hI : ⊤ ≤ g₀ ⁻¹ᵁ chart G i) (hJ : ⊤ ≤ f₀ ⁻¹ᵁ chart F j)
    (h : ∀ (τ : Reader D) (c : C.L),
      Identifies (generic C) τ c U u a → Identifies (generic C) τ c W s b) :
    (Scheme.ΓSpecIso (CommRingCat.of C.L)).hom
      (actualOpenFrameSections (I i) hI ((actualOpenFrameSections (J j) hJ).symm 1)) ∈
      (algebraMap C.B C.L).range := by
  obtain ⟨z,hz⟩ := integral_on_target F C v f₀ fa hv hf
    (chart F) (frames F).frame (frames F).covers j hj hJ
  exact frame_integral C g₀ gb hg (chart G) (frames G).frame (frames G).covers i hi hI
    (J j) hJ z (propagate F G u s a b (generic C) _ _ (h _ _) hz)

end Valuation

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
