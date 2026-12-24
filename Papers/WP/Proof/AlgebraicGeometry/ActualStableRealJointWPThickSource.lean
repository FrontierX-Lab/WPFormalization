import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickTest

/-! A local trinion estimate on arbitrary rational pointed families. -/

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

def testBound (D : StableMarkedCurveFamily k 0 (n + 1)) [Smooth D.prestable.projection]
    (W K : ℝ) : Prop :=
  ∃ (w : Fin 3 ↪ Fin (n + 1)) (v : D.prestable.curve ≅ C.prestable.curve),
    w 0 = 0 ∧ (∀ i, D.prestable.marks (w i) ≫ v.hom = C.prestable.marks i) ∧
    v.hom ≫ C.prestable.projection = D.prestable.projection ∧
    ∀ (L : AtMark D) (t : ℂ → ℂ), DifferentiableAt ℂ t 0 → t 0 = 0 →
      (∀ᶠ z in 𝓝 0, L.D.point z ≫ v.hom = (loc h₃ C false (t z)).point) →
      W * Real.exp (L.logArea hr U) ≤ K * Complex.normSq (deriv t 0)


theorem scalar_control {a b c d e t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (h : c < d) (he : e * t = d * a * (2 * b)) :
    a * b ≤ e / c * t := by
  rw [div_mul_eq_mul_div,le_div_iff₀ hc,he]
  calc
    _ ≤ a * b * (2 * d) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_pos ha hb).le
    _ = _ := by ring

theorem trinion_control
    (D : StableMarkedCurveFamily k 0 (n + 1)) [Smooth D.prestable.projection]
    (c : unit k ≅ markedCotangent D 0) (δ : ℝ) (hδ : 0 < δ)
    (v : D.prestable.curve ⟶ C.prestable.curve)
    (he : D.prestable.marks 0 ≫ v = 𝟙 k ≫ (σ))
    (hk : δ < Complex.normSq (e₀ (unitCoefficient
      (Derivative.image (σ) (D.prestable.marks 0) s v (𝟙 k) he ≫ c.inv))))
    (φ : ℂ → ℂ) (hd : DifferentiableAt ℂ φ 0)
    (hφ : ∀ᶠ w in 𝓝 0, ∃ h : ⊤ ≤ (loc h₃ C false w).point ⁻¹ᵁ a.U.val,
      φ w = actualMarkedOpenEvaluation (loc h₃ C false w).point a.U.val h a.t)
    (L : AtMark D) (t : ℂ → ℂ) (ht : DifferentiableAt ℂ t 0) (ht₀ : t 0 = 0)
    (ht' : ∀ᶠ z in 𝓝 0, L.D.point z ≫ v = (loc h₃ C false (t z)).point) :
    cotangentWeight hr U c * Real.exp (L.logArea hr U) ≤
      Complex.normSq (deriv φ 0 * (a.psiUnit s : ℂ)) / δ * Complex.normSq (deriv t 0) := by
  have hv := scalar_area C D L v he a s c φ hd hφ t ht ht₀ ht' hr U
  exact scalar_control (cotangentWeight_pos hr U _) (Real.exp_pos _) hδ hk hv


end Tail
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
