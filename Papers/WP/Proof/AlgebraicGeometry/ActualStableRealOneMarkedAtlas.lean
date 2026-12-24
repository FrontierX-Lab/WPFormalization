import Papers.WP.Proof.AlgebraicGeometry.ActualStableOnePointEtaleAtlas
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealCompact

/-! Both fixed short Weierstrass charts as a full atlas in the fundamental pairing formalism. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.OneMarked

open ComplexEtale StableMarkedFamilyOver
local notation "K" => Spec (CommRingCat.of ℂ)
local notation "X₁" => Spec (CommRingCat.of (Polynomial ℂ))

def normalized (b : Bool) : Family 1 1 where
  base := X₁
  noetherian := inferInstance
  «ground» := actualOnePointNormalizedChartGround
  family := actualOnePointFixedNormalizedEtaleChart b

theorem normalized_atlas : chartAtlas normalized := by
  intro X
  obtain ⟨Y, h, ht, hx, _⟩ := exists_actualStableOnePointEtaleAtlasPullback X.ground X.family
  let e (b : Bool) := (h b).some
  exact ⟨fun b => (Y b).left, fun b => MarkedChartSpan.represented (e b),
    fun b => MarkedChartSpan.represented_universal (e b), ht, hx⟩

def normalizedPairs (P : Pieces normalized 1) : P.Pairs :=
  P.pairs normalized_atlas (by decide)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.OneMarked
