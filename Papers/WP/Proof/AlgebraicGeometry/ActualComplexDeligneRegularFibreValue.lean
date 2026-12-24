import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneRegularDerivative
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFamilyScalar

/-! Read a regular local logarithmic quotient on a single smooth fibre. -/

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
    (C : StableMarkedCurveFamily (aff R) g n)
    (z : k ⟶ aff R) [Smooth (cartesianStableFamily C z).prestable.projection]
    (B : Lift hr (cartesianStableFamily C z))
    (s : unit B.A.base ≅ markedCotangent B.A.family 0)

local notation "D" => cartesianStableFamily C z
local notation "f" => pullback.fst (PointedPrestableFamily.projection
  (StableMarkedCurveFamily.prestable C)) z
local notation "a" => actualStableCanonicalModuleLine_baseChangeIso_arbitraryBase C z
local notation "b" => actualStableCanonicalLogarithmicLine_baseChangeIso_arbitraryBase C z

theorem logFibre.fibre {i : Fin (A C).size} {j : Fin (A D).size}
    (hi : inFrame C (B.point ≫ f) i) (hj : inFrame D B.point j)
    {w : ℂ} (hw : logFibre C z B s i w) :
    letI := separated C
    ∃ v : ℂ, FibreRead B s j v ∧
      w = (lineUnit (G := C) (H := D) f b hi hj : ℂ) * v := by
  let _ := separated C
  obtain ⟨h, E, hE, rfl⟩ := hw
  obtain ⟨L₁, hL⟩ := Omega.exists_reads ((A D).frame j) B.point hj
  have hu := actualMarkedLogarithmicInclusion_baseChange C z
  let hI := mark_target_iso f a b (I C) (I D) B.point hu
  exact ⟨_, ⟨hI, L₁, hL, rfl⟩, (atFibre_fibre C z B s _).trans
    (lineUnit_factor (C := C) («D» := D) f a b hi hj hE hL hu (derivative B s)).symm⟩

open System.FrameGauge Deligne

theorem logFibre.value {i : Fin (A C).size}
    (hi : inFrame C (B.point ≫ f) i)
    {w : ℂ} (hw : logFibre C z B s i w) :
    letI := separated C
    ∃ (j : Fin (A D).size) (v : ℂ), inFrame D B.point j ∧ FibreRead B s j v ∧
      ∀ (q : PowerPair C) (r : ℝ),
        logValue q i (B.point ≫ f) (r * Complex.normSq w) =
        logValue (fibrePair C z q) j B.point (r * Complex.normSq v) := by
  let _ := separated C
  obtain ⟨j, hj⟩ := inFrame.exists_at D B.point
  obtain ⟨v, hv, he⟩ := hw.fibre C z B s hi hj
  refine ⟨j, v, hj, hv, ?_⟩
  intro q r
  refine logValue_along (C := C) («D» := D) (y := B.point) (i := i) (j := j)
    (w := r * Complex.normSq w) (u := r * Complex.normSq v)
    f b q (fibrePair C z q) hi hj ?_ ?_ ?_
  · rw [← along_pull C z]
    rfl
  · rw [← along_pull C z]
    rfl
  rw [he, map_mul, mul_comm (Complex.normSq _), mul_assoc]

end Vertical

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
