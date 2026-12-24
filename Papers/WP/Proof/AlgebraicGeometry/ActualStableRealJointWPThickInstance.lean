import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickAssemble
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickScalarTransfer

/-! The trinion bound in neighborhoods of all stable rational curves. -/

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



namespace Tail


open SepTree.Cutting
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
local notation "P" => Scheme.Modules.pullback


variable (C : StableMarkedCurveFamily k 0 3) (A : Family 0 (n + 1))
    [IsAffine A.base] [IsReduced A.base] (x : Point A.base)

open WP.Geometry.SectionConormal.BaseChange WP.Geometry.IntrinsicConormalMatching.Coherence
open WP.Geometry.ModuleHomSheaf.Pullback
open Fibre.MarkDisk StableReal.Joint StableReal.Joint.Surface
open Deligne Deligne.Sections Deligne.Retained Deligne.Retained.Valuation

variable (X : StableMarkedCurveFamily k g (n + 1)) (Z : AtMark X)
    (u : X.prestable.curve ⟶ C.prestable.curve)
    (h : X.prestable.marks 0 ≫ u = 𝟙 k ≫ C.prestable.marks 0)
    (a : Retained.Chart C 0) (b : Retained.Chart X 0)
    (s : unit k ≅ markedCotangent C 0) (r : unit k ≅ markedCotangent X 0)

local notation "σ" => C.prestable.marks 0
local notation "τ" => X.prestable.marks 0
local notation "e₀" => Iso.hom (Scheme.ΓSpecIso (CommRingCat.of ℂ))

open scoped Manifold
open Sphere Filter Metric
local notation "h₃" => (of_decide_eq_true rfl : 2 < 2 * 0 + 3)
variable [Smooth C.prestable.projection]

variable {ι' : Type} {Y' : ι' → Family 0 (n + 1)} {B : Pieces Y' d}
    {j : Index Y'} {z : Model d} (hz : z ∈ (B j).coordinates.domain)

local notation "A₀" => B.family j
local notation "η" => StableMarkedFamilyOver.ground (A₀)
local notation "p" => FramedChart.coordinates (B j)
local notation "X₀" => StableMarkedFamilyOver.family (A₀)
local notation "τ₀" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable X₀)
local notation "f" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable X₀)
local notation "l" => FramedChart.frames (B j) 0

variable {hr : 2 < 2 * 0 + n} (U : UniformizesCurves hr)

def scalarPositive
    (D : StableMarkedCurveFamily k 0 (n + 1))
    (c : unit k ≅ markedCotangent D 0) (δ : ℝ)
    (v : D.prestable.curve ⟶ C.prestable.curve)
    (he : D.prestable.marks 0 ≫ v = 𝟙 k ≫ (σ)) : Prop :=
  δ < Complex.normSq (e₀ (unitCoefficient
    (Derivative.image (σ) (D.prestable.marks 0) s v (𝟙 k) he ≫ c.inv)))

omit [IsAffine A.base] [IsReduced A.base] [Smooth C.prestable.projection] in
theorem scalar_instance
    (r₀ : unit A.base ≅ markedCotangent A.family 0)
    (q : A.family.prestable.curve ⟶ C.prestable.curve)
    (he : A.family.prestable.marks 0 ≫ q = A.ground ≫ (σ))
    (δ : ℝ) (y : Point A.base) (hy : y ≫ A.ground = 𝟙 _)
    (hi : δ < Complex.normSq (complexPointEval y (scalar C A s r₀ q he)))
    (he' : (cartesianStableFamily A.family y).prestable.marks 0 ≫
      pullback.fst A.family.prestable.projection y ≫ q = 𝟙 k ≫ (σ)) :
    scalarPositive C s (cartesianStableFamily A.family y) (fibreFrame y r₀) δ _
      he' :=
  scalar_transfer C A s r₀ q he δ y hy hi he'

end Tail
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
