import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneValuationReadSection
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneValuationIdentify
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneValuationAvoidance

/-! Alignment of logarithmic powers across addition and deletion of a mark. -/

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

open ValuedPower ArbitraryLogarithmic

local notation "G" => kept F k h

variable {L : Type} [Field L]
    (s : pt L ⟶ F.prestable.curve)
    (hs : Disjoint (Set.range s) (Set.range (sectionAt F k)))
    (x : ringOf (kept F k h))

private theorem comp_apply {A B D : Type} [CommRing A] [CommRing B] [CommRing D]
    [Algebra R A] [Algebra R B]
    (u : A →ₐ[R] B) (v : B →+* D) (w : A →+* D)
    (e : v.comp u.toRingHom = w) (y : A) : v (u y) = w y :=
  RingHom.congr_fun e y

include hs in
theorem aligned_raise :
    Aligned G F s s x (raiseSection F k h x) := by
  intro D b
  let _ := addition_pull_iso F k h s hs
  let a := asIso ((Scheme.Modules.pullback s).map (addition F k h)) ≪≫ b
  refine ⟨a,?_,?_⟩
  · intro V _ _ γ τ c hc
    exact (identifies_iff F k h γ τ c s b a rfl).mp hc
  · intro ι O I hO
    exact (comp_apply (raiseSection F k h) _ _ (read_raise F k h s b a rfl O I hO) x).symm

include hs in
theorem aligned_lower :
    Aligned F G s s (raiseSection F k h x) x := by
  intro D a
  let _ := addition_pull_iso F k h s hs
  let b := (asIso ((Scheme.Modules.pullback s).map (addition F k h))).symm ≪≫ a
  have ha : (Scheme.Modules.pullback s).map (addition F k h) ≫ b.hom = a.hom :=
    IsIso.hom_inv_id_assoc ((Scheme.Modules.pullback s).map (addition F k h)) a.hom
  refine ⟨b,?_,?_⟩
  · intro V _ _ γ τ c hc
    exact (identifies_iff F k h γ τ c s b a ha).mpr hc
  · intro ι O I hO
    exact comp_apply (raiseSection F k h) _ _ (read_raise F k h s b a ha O I hO) x

end Valuation

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
