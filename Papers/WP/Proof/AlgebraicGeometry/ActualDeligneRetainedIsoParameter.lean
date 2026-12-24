import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRetainedRingIso
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRetainedLogTransport

/-! The omitted section is preserved scheme-theoretically on a nested chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained

open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.ModuleHomSheaf
open WP.Geometry.ModuleHomSheaf.UnitPullback WP.Geometry.ModuleHomSheaf.Pullback
open Scheme.IdealSheafData WP.Geometry.SectionConormal.Comparison Sections

local notation:max "pt " R:max => Spec (CommRingCat.of R)

namespace Valuation
open ArbitraryLogarithmic

variable {R : Type} [CommRing R] {g n : ℕ}
    (j : Fin (n + 1))
    {F G : StableMarkedCurveFamily (pt R) g (n + 1)}
    (h : HasFiniteGeometricAutomorphisms (Relative.retained F j))
    (k : HasFiniteGeometricAutomorphisms (Relative.retained G j))


open Coefficients
local notation "L" => actualStableCanonicalLogarithmicLine_arbitraryBase
local notation "C" => actualStableLogarithmicFiniteFrames_arbitraryBase
variable (e : F ≅ G) (x : Chart F j) (y : Chart G j)
    (l : y.U.val ≤ e.inv.iso.hom ⁻¹ᵁ x.U.val)

local notation "f" => Iso.hom (MarkedFamilyIso.iso (Iso.inv e))
local notation "b" => actualStableCanonicalLogarithmicLine_familyIso_arbitraryBase
  (F := F) (H := G) (Iso.inv e)
local notation "w" => Chart.ratio x y f b l
local notation "U" => kept F j h
local notation "W" => kept G j k
local notation "P" => Fresh.coverOf F
local notation "Q" => Fresh.coverOf G
local notation "A" => ActualStableLogarithmicFiniteFramesArbitraryBase.frame (C F)
local notation "B" => ActualStableLogarithmicFiniteFramesArbitraryBase.frame (C G)

include h k in
theorem iso_parameter :
    ∃ u : y.valuesˣ, e.inv.iso.hom.appLE _ _ l x.t = y.t * (u : y.values) :=
  parameters (X := F.prestable.curve) (Y := G.prestable.curve)
    (M := L U) (M' := L F) (N := L W) (N' := L G)
    (Fresh.coverOf U) (C U).frame P A f
    (actualStableCanonicalLogarithmicLine_familyIso_arbitraryBase
      (F := U) (H := W) (oldHom j h k e.inv)) b
    (Fresh.coverOf W) (C W).frame Q B (C U).covers (C F).covers
    (addition F j h) (addition G j k) (inclusionLine_familyIso j h k e.inv)
    x.hi x.hj l y.hi y.hj x.factor y.factor

theorem common_chart [IsLocalRing R] :
    ∃ z : Chart G j, z.U.val ≤ e.inv.iso.hom ⁻¹ᵁ x.U.val ∧ z.U.val ≤ y.U.val := by
  have ht : sectionAt G j ⁻¹ᵁ (e.inv.iso.hom ⁻¹ᵁ x.U.val ⊓ y.U.val) = ⊤ := by
    apply top_unique
    intro a _
    constructor
    · change (G.prestable.marks j ≫ e.inv.iso.hom) a ∈ x.U.val
      rw [e.inv.marks]
      exact show a ∈ sectionAt F j ⁻¹ᵁ x.U.val by rw [x.contains]; trivial
    · exact show a ∈ sectionAt G j ⁻¹ᵁ y.U.val by rw [y.contains]; trivial
  obtain ⟨z,hz⟩ := Chart.inside G j _ ht
  exact ⟨z,hz.trans inf_le_left,hz.trans inf_le_right⟩

end Valuation

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
