import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneValuationDifferential

/-! Pointwise compatibility of the differential before and after adding the pole. -/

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

local notation "line" => actualStableCanonicalLogarithmicLine_arbitraryBase
local notation "moduleLine" => actualStableCanonicalModuleLine_arbitraryBase
local notation "frame" => actualValuationCanonicalFrame

variable {R : Type} [CommRing R] {g n : ℕ}
  (F : StableMarkedCurveFamily (pt R) g (n + 1)) (k : Fin (n + 1))
  (h : HasFiniteGeometricAutomorphisms (Relative.retained F k))

local notation "G" => kept F k h

variable {L : Type} [Field L] {N : (pt L).Modules}
    {V : Type} [CommRing V] [Algebra V L] (γ : Derivation V L L)
    (τ : Reader N) (c : L)
    (s : pt L ⟶ F.prestable.curve)
    (b : (Scheme.Modules.pullback s).obj (line F) ≅ N)
    (a : (Scheme.Modules.pullback s).obj (line (kept F k h)) ≅ N)

private theorem value_add_mark {X : Scheme.{0}} {I J : X.Modules} (m : I ⟶ J)
    (u : pt L ⟶ X) {U : X.Opens} (e : u ⁻¹ᵁ U = ⊤)
    (b : (Scheme.Modules.pullback u).obj J ≅ N) (a : (Scheme.Modules.pullback u).obj I ≅ N)
    (ha : (Scheme.Modules.pullback u).map m ≫ b.hom = a.hom) (x : Γ(I,U)) :
    value τ u a e x = value τ u b e (m.app U x) := by
  unfold value
  rw [← ha, Adjunction.homEquiv_naturality_left]
  rfl

private theorem value_diff {x : F.prestable.curve} (W : F.prestable.curve.affineOpens)
    (i : W.val ≤ (frame F x).originalOpen) (e : s ⁻¹ᵁ W.val = ⊤)
    (ha : (Scheme.Modules.pullback s).map (addition F k h) ≫ b.hom = a.hom)
    (r : Γ(F.prestable.curve,W.val)) :
    value τ s a e (differential G W i r) = value τ s b e (differential F W i r) :=
  (value_add_mark τ (addition F k h) s e b a ha _).trans
    (congrArg (value τ s b e) (differential_add F k h W i r))

theorem identifies_iff
    (ha : (Scheme.Modules.pullback s).map (addition F k h) ≫ b.hom = a.hom) :
    Identifies γ τ c G s a ↔ Identifies γ τ c F s b := by
  constructor
  · intro z x W i e r
    exact (z (x := x) W i e r).trans (congrArg (c * ·)
      (value_diff F k h τ s b a (x := x) W i e ha r))
  · intro z x W i e r
    exact (z (x := x) W i e r).trans (congrArg (c * ·)
      (value_diff F k h τ s b a (x := x) W i e ha r).symm)

end Valuation

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
