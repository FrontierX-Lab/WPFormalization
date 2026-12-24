import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneReadValue
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFamilyScalar

/-! Transfer of a family reading through an arbitrary marked isomorphism between two fibres. -/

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

open System.FrameGauge Deligne
local notation "π₀" => ArbitraryLogarithmic.pull

variable {hr : 2 < 2 * g + n} {R T : Type} [CommRing R] [CommRing T]
    (C : StableMarkedCurveFamily (aff R) g n) [Smooth C.prestable.projection]
    (D : StableMarkedCurveFamily (aff T) g n) [Smooth D.prestable.projection]
    (z : k ⟶ aff R) (z' : k ⟶ aff T)
    (B : Lift hr (cartesianStableFamily C z))
    (W : Lift hr (cartesianStableFamily D z'))
    (s : unit B.A.base ≅ markedCotangent B.A.family 0)
    (l : unit W.A.base ≅ markedCotangent W.A.family 0)

local notation "C₀" => cartesianStableFamily C z
local notation "D₀" => cartesianStableFamily D z'
local notation "f" => pullback.fst (PointedPrestableFamily.projection
  (StableMarkedCurveFamily.prestable C)) z
local notation "g₀" => pullback.fst (PointedPrestableFamily.projection
  (StableMarkedCurveFamily.prestable D)) z'

theorem logNumber.compare {i : Fin (A C).size} {j : Fin (A D).size}
    (a : (D₀) ⟶ (C₀)) (ht : B.point = W.point ≫ a.iso.hom)
    (hi : inFrame C (B.point ≫ f) i) (hj : inFrame D (W.point ≫ g₀) j)
    {v w : ℂ} (hv : logNumber C z B s i v) (hw : logNumber D z' W l j w)
    (m m' : ℝ)
    (hm : ∀ c : B.source ⟶ W.source, ∀ u u' : ℂ,
      (α₀).hom (markedCotangentTransition c 0 s l).val * u = u' →
        m * Complex.normSq u = m' * Complex.normSq u')
    (q : PowerPair C) (q' : PowerPair D)
    (h₁ : (fibrePair C z q).cubic.val = forward (asFamilyIso a)
      ((fibrePair D z' q').cubic.val))
    (h₂ : (fibrePair C z q).quad.val = forward (asFamilyIso a)
      ((fibrePair D z' q').quad.val)) :
    logValue q i (B.point ≫ f) (m * Complex.normSq v) =
      logValue q' j (W.point ≫ g₀) (m' * Complex.normSq w) := by
  let _ := separated C
  let _ := separated D
  let _ : Smooth (C₀).prestable.projection :=
    inferInstanceAs (Smooth (pullback.snd C.prestable.projection z))
  let _ : Smooth (D₀).prestable.projection :=
    inferInstanceAs (Smooth (pullback.snd D.prestable.projection z'))
  obtain ⟨i₁,u,hi₁,hu,he⟩ := logNumber.value C z B s hi hv
  obtain ⟨j₁,u',hj₁,hu',he'⟩ := logNumber.value D z' W l hj hw
  exact (he q m).trans ((FibreRead.value (C := C₀) (D := D₀) (hr := hr) (i := i₁) (j := j₁)
    (v := u) (w := u') a B W s l ht hi₁ hj₁ hu hu' m m' hm
    (fibrePair C z q) (fibrePair D z' q') h₁ h₂).trans (he' q' m').symm)

end Vertical

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
