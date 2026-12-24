import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFibreRead

/-! The specialization scalar is the frame multiplier times the intrinsic fibre scalar. -/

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

variable {hr : 2 < 2 * g + n} {R : Type} [CommRing R]
    (C : StableMarkedCurveFamily (aff R) g n) [Smooth C.prestable.projection]
    (z : k ⟶ aff R)
    (B : Lift hr (cartesianStableFamily C z))
    (s : unit B.A.base ≅ markedCotangent B.A.family 0)

local notation "D" => cartesianStableFamily C z
local notation "f" => pullback.fst (PointedPrestableFamily.projection
  (StableMarkedCurveFamily.prestable C)) z
local notation "a" => actualStableCanonicalModuleLine_baseChangeIso_arbitraryBase C z
local notation "b" => actualStableCanonicalLogarithmicLine_baseChangeIso_arbitraryBase C z

theorem logNumber.fibre {i : Fin (A C).size} {j : Fin (A D).size}
    (hi : inFrame C (B.point ≫ f) i) (hj : inFrame D B.point j)
    {w : ℂ} (hw : logNumber C z B s i w) :
    letI := separated C
    letI : Smooth (D).prestable.projection :=
      inferInstanceAs (Smooth (pullback.snd C.prestable.projection z))
    ∃ v : ℂ, FibreRead B s j v ∧
      w = (lineUnit (G := C) (H := D) f b hi hj : ℂ) * v := by
  let _ := separated C
  let _ : Smooth (D).prestable.projection :=
    inferInstanceAs (Smooth (pullback.snd C.prestable.projection z))
  obtain ⟨h,E,hE,rfl⟩ := hw
  obtain ⟨L₁,hL⟩ := Omega.exists_reads ((A D).frame j) B.point hj
  have hu := actualMarkedLogarithmicInclusion_baseChange C z
  let hI := mark_target_iso f a b (I C) (I D) B.point hu
  exact ⟨_,⟨hI,L₁,hL,rfl⟩, (atFamily_fibre C z B s _).trans
    (lineUnit_factor (C := C) («D» := D) f a b hi hj hE hL hu (derivative B s)).symm⟩

end Vertical

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
