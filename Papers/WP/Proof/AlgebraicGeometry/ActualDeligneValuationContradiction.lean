import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneValuationUnitTest

/-! A unit on the source cannot come from a scalar in the maximal ideal. -/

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

local notation "t" => Spec.map (CommRingCat.ofHom (algebraMap V K))
local notation "U" => cartesianStableFamily F (Spec.map (CommRingCat.ofHom (algebraMap V K)))
local notation "W" => cartesianStableFamily G (Spec.map (CommRingCat.ofHom (algebraMap V K)))
local notation "p" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable F)
local notation "q" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable G)

variable {x : G.prestable.curve} (C : ActualStableGaussCentre K G x)
    (u : pt C.L ⟶
      (cartesianStableFamily F (Spec.map (CommRingCat.ofHom (algebraMap V K)))).prestable.curve)
    (s : pt C.L ⟶
      (cartesianStableFamily G (Spec.map (CommRingCat.ofHom (algebraMap V K)))).prestable.curve)
    (v : pt C.B ⟶ F.prestable.curve)

local notation "f₀" => u ≫ pullback.fst p t
local notation "g₀" => s ≫ pullback.fst q t

set_option maxRecDepth 3200 in
set_option maxHeartbeats 2100000 in
-- Evaluate the sections and the scalar through the same pullbacks at a chosen Gauss centre.
theorem impossible
    [Flat (Spec.algebraMap C.B C.L ≫ v)] [SurjectiveOnStalks (Spec.algebraMap C.B C.L ≫ v)]
    (hf : Spec.algebraMap C.B C.L ≫ v = f₀)
    (hg : Spec.algebraMap C.B C.L ≫ C.b = g₀)
    (hs : s ≫ (W).prestable.projection = Spec.algebraMap K C.L)
    (hv : v ≫ p = Spec.algebraMap V C.B)
    (i : Fin (frames G).size) (j : Fin (frames F).size)
    (hi : x ∈ chart G i) (hj : v (closedPoint C.B) ∈ chart F j)
    {d : ℕ} (y : power F d) (w : power G d) (z : ringOf W)
    (hw : C.b ⁻¹ᵁ (⊤ ⊓ chart G i) = ⊤)
    (hunit : IsUnit (affineTargetSectionMap C.b hw (w.val i)))
    (r : V) (hr : r ∈ maximalIdeal V)
    (ha : Aligned U W u s (pull F t (pack F y)) z)
    (he : pull G t (pack G w) = algebraMap V K r • z)
    {D : (pt C.L).Modules} (b : (Scheme.Modules.pullback s).obj (line W) ≅ D) : False := by
  obtain ⟨a,h,hh⟩ := @ha D b
  have hu : v ⁻¹ᵁ chart F j = ⊤ := Scheme.preimage_eq_top_of_closedPoint_mem v hj
  have hw' : C.b ⁻¹ᵁ chart G i = ⊤ :=
    Scheme.preimage_eq_top_of_closedPoint_mem C.b (by rw [C.centre]; exact hi)
  have hu' : v ⁻¹ᵁ (⊤ ⊓ chart F j) = ⊤ := by rw [top_inf_eq,hu]
  have hI := inverse_top C.b g₀ hg hw'
  have hJ := inverse_top v f₀ hf hu
  have ht := integral F G C u s v a b hf hg hv i j hi hj hI hJ (@h V _ _ (generic C))
  let B := composite (pullback.fst q t) (overLine G t) s b
  let A := composite (pullback.fst p t) (overLine F t) u a
  let P := inverseChart (chart F) f₀
  let H := inherited (chart F) (frames F).frame f₀ A (frames F).covers
  have hP : iSup P = ⊤ := inverseCover (chart F) f₀ (frames F).covers
  have hcomp := @scale_read V _ K _ _ g m n F G C.L _ _ u s D a b _ P H hP hs
    (pack F y) (pack G w) z
    (algebraMap V K r) (@hh _ P H hP) he
  have hl : algebraMap K C.L (algebraMap V K r) = algebraMap C.B C.L (algebraMap V C.B r) := by
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have eq := @contradiction_any V C.B C.L inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance g m n d F G D g₀ f₀ B A y w
    (algebraMap K C.L (algebraMap V K r))
  have e1 := eq hcomp
  have e2 := e1 i j hI hJ C.b v hg hf hw hu' hunit
  have e3 := e2 ht
  exact @e3 (IsFractionRing.injective C.B C.L) r hr hl

end Valuation

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
