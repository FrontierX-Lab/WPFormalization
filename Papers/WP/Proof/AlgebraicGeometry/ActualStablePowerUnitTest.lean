import Papers.WP.Proof.AlgebraicGeometry.ActualStableTransportComparison

/-! Translate the ring comparison to the contradiction at one special component. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.ValuedPower

open IsLocalRing
open WP.AlgebraicGeometry.CurveGenus

variable {V B L : Type} [CommRing V] [IsLocalRing V] [CommRing B] [Field L]
    [Algebra V B] [IsLocalHom (algebraMap V B)] [Algebra B L]
    {g n d : ℕ} (F G : StableMarkedCurveFamily (Spec (CommRingCat.of V)) g n)
    {D : (Spec (CommRingCat.of L)).Modules}

local notation "C" => actualStableLogarithmicFiniteFrames_arbitraryBase
local notation "line" => actualStableCanonicalLogarithmicLine_arbitraryBase
local notation "S" => Spec (CommRingCat.of L)

variable (f : Spec (CommRingCat.of L) ⟶ G.prestable.curve)
    (g' : Spec (CommRingCat.of L) ⟶ F.prestable.curve)
    (b : (Scheme.Modules.pullback f).obj
      (actualStableCanonicalLogarithmicLine_arbitraryBase G) ≅ D)
    (c : (Scheme.Modules.pullback g').obj
      (actualStableCanonicalLogarithmicLine_arbitraryBase F) ≅ D)

private abbrev origin := inherited (chart G) (C G).frame f b (C G).covers
private abbrev dest := inherited (chart F) (C F).frame g' c (C F).covers
omit [IsLocalRing V] in
private theorem dest_cover : iSup (inverseChart (chart F) g') = ⊤ :=
  inverseCover (chart F) g' (C F).covers

local notation "E" => origin G f b
local notation "H" => dest F g' c
local notation "P" => inverseChart (chart F) g'
local notation "hP" => dest_cover F g'

theorem contradiction_at_test
    (x : power F d) (y : power G d) (r : L)
    (he : read G P H hP f b (pack G y) =
      algebraMap L (readings P H) r * read F P H hP g' c (pack F x))
    (i : Fin (C G).size) (j : Fin (C F).size) (hi : ⊤ ≤ f ⁻¹ᵁ chart G i)
    (hj : ⊤ ≤ g' ⁻¹ᵁ chart F j)
    (u : Spec (CommRingCat.of B) ⟶ G.prestable.curve)
    (v : Spec (CommRingCat.of B) ⟶ F.prestable.curve)
    (hf : Spec.algebraMap B L ≫ u = f) (hg : Spec.algebraMap B L ≫ v = g')
    (hu : u ⁻¹ᵁ (⊤ ⊓ chart G i) = ⊤) (hv : v ⁻¹ᵁ (⊤ ⊓ chart F j) = ⊤)
    (hy : IsUnit (affineTargetSectionMap u hu (y.val i)))
    (ht : (Scheme.ΓSpecIso (CommRingCat.of L)).hom
      (actualOpenFrameSections (E i) hi ((actualOpenFrameSections (H j) hj).symm 1)) ∈
      (algebraMap B L).range)
    (inj : Function.Injective (algebraMap B L))
    {a : V} (ha : a ∈ maximalIdeal V) (hr : r = algebraMap B L (algebraMap V B a)) : False := by
  exact impossible_at_unit (chart G) (C G).frame f b (C G).covers
    (chart F) (C F).frame g' c (C F).covers y x
    (affineGroundConstantsTop (𝟙 (S)) r) he i j hi hj
    ((C G).opens i).property ((C F).opens j).property u v hf hg hu hv hy ht inj ha
    ((scalar_image r).trans hr)

end WP.AlgebraicGeometry.MarkedCurves.ValuedPower
