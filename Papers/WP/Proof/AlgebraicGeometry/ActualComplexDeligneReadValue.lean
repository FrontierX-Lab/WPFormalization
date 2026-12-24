import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneLogAlong

/-! Use the marked metric on the source to identify fibre logarithms. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Fibre

open Tail SepTree.Cutting

namespace Vertical

open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.SectionConormal.BaseChange WP.Geometry.IntrinsicConormalMatching.Coherence
open StableReal.OneMarked SepTree SepTree.AxisChart
local notation:max "aff " R:max => Spec (CommRingCat.of R)

open WP.Geometry.ModuleHomSheaf.UnitPullback Position
open Deligne.Adjunction


open Deligne.Split.Vanishing ArbitraryLogarithmic

local notation "P" => Scheme.Modules.pullback
local notation "α₀" => Scheme.ΓSpecIso (CommRingCat.of ℂ)
local notation "L" => actualStableCanonicalLogarithmicLine_arbitraryBase
local notation "K" => actualStableCanonicalModuleLine_arbitraryBase
local notation "A" => actualStableLogarithmicFiniteFrames_arbitraryBase
local notation "I" C => actualStableMarkedLogarithmicTwist_inclusion C (K C)

variable {hr : 2 < 2 * g + n} {C D : StableMarkedCurveFamily k g n}
    [Smooth C.prestable.projection] [Smooth D.prestable.projection] (a : D ⟶ C)
    (B : Lift hr C) (W : Lift hr D)
    (s : unit B.A.base ≅ markedCotangent B.A.family 0)
    (l : unit W.A.base ≅ markedCotangent W.A.family 0)

local notation "M₀" => actualStableCanonicalModuleLine_familyIso_arbitraryBase
    (F := C) (H := D) a
local notation "t" => Lift.point W ≫ Iso.hom (MarkedFamilyIso.iso a)

open System.FrameGauge Deligne
local notation "f" => Iso.hom (MarkedFamilyIso.iso a)
local notation "b" => actualStableCanonicalLogarithmicLine_familyIso_arbitraryBase
    (F := C) (H := D) a

omit [Smooth C.prestable.projection] [Smooth D.prestable.projection] in
theorem back_along {v : ringOf C} {w : ringOf D}
    (h : v = forward (asFamilyIso a) w) :
    forward (asFamilyIso a).symm v = w := by
  rw [h,← RingHom.comp_apply,forward_comp,Iso.self_symm_id,forward_id,RingHom.id_apply]

omit [Smooth C.prestable.projection] [Smooth D.prestable.projection] in
theorem along_arrow :
    forward (asFamilyIso a).symm =
    actualRankOneSectionRing_pullbackToFrames (charts C) (A C).frame f b
      (A C).covers (charts D) (A D).frame (A D).covers := rfl

theorem FibreRead.value {i : Fin (A C).size} {j : Fin (A D).size}
    (ht : B.point = t)
    (hi : inFrame C B.point i) (hj : inFrame D W.point j)
    {v w : ℂ} (hv : FibreRead B s i v) (hw : FibreRead W l j w)
    (m m' : ℝ)
    (hm : ∀ c : B.source ⟶ W.source, ∀ z z' : ℂ,
      (α₀).hom (markedCotangentTransition c 0 s l).val * z = z' →
        m * Complex.normSq z = m' * Complex.normSq z')
    (q : PowerPair C) (q' : PowerPair D)
    (h₁ : q.cubic.val = forward (asFamilyIso a) q'.cubic.val)
    (h₂ : q.quad.val = forward (asFamilyIso a) q'.quad.val) :
    logValue q i B.point (m * Complex.normSq v) =
      logValue q' j W.point (m' * Complex.normSq w) := by
  rw [ht] at hi ⊢
  obtain ⟨c,hc⟩ := FibreRead.transport a B W s l ht hi hj hv hw
  have hc₁ := back_along a (v := q.cubic.val) (w := q'.cubic.val) h₁
  have hc₂ := back_along a (v := q.quad.val) (w := q'.quad.val) h₂
  rw [along_arrow a] at hc₁ hc₂
  exact logValue_along (C := C) (D := D) f b q q' hi hj hc₁ hc₂ (by
    rw [hm c _ _ hc,map_mul,mul_comm (Complex.normSq _),mul_assoc])

end Vertical

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
