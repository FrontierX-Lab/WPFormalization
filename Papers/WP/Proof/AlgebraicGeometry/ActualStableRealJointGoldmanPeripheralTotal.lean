import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanCutCharacter

/-! All marked ends contribute once to the oriented surface functional. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource

namespace Physical.Holonomy.Goldman.Periods

open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise

variable {g n : ℕ} {hr : 2 < 2 * g + n}
  {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : ClassicalFNCoordinates D L)
  {M : WPSource.GeometricMarkingGroup P}
  (C : BorderedWP.InversePrecompositionAction P L M)

local notation "d₀" => WP.dimension g n
local notation "V" => RealModel (WP.dimension g n)
local notation "X₀" => BorderedWP.MarkedClass P L
local notation "Word" => Deck G.val
local notation "Raw" => BorderedWP.MarkedRepresentation P L
local notation "Idx" => Index (families hr)

variable {u : RealModel (WP.dimension g n) → BorderedWP.MarkedRepresentation P L}
  {x : RealModel (WP.dimension g n)} {j : Fin (WP.dimension g n)}
  {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass P L}

local notation "Z₀" => BorderedWP.toMarkedClass ∘ u

theorem peripheral_total (R : Cut D j) (hp : ∀ a ∈ ends R, ForwardEnd P a)
    (he : (ends R).length = n)
    (hχ : ∀ t i : Fin n, ∃ χ : Word → ℝ, (∀ a b, χ (a * b) = χ a + χ b) ∧
      ∀ k, χ (P.generator k) = (if t = k then 1 else 0) - (if i = k then 1 else 0))
    (r : ConjClasses Word → ℝ) :
    ((endClasses R).map r).sum = ∑ t, r (ConjClasses.mk (P.generator t)) := by
  by_cases h : n = 0
  · subst n
    simp [endClasses, List.length_eq_zero_iff.mp he]
  have h₀ := cut_character_sum R hp hχ r
  rw [he] at h₀
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr h) h₀

theorem surface_peripheral (hu : Regular u x) (R : Cut D j)
    (hp : ∀ a ∈ ends R, ForwardEnd P a) (he : (ends R).length = n)
    (hχ : ∀ t i : Fin n, ∃ χ : Word → ℝ, (∀ a b, χ (a * b) = χ a + χ b) ∧
      ∀ k, χ (P.generator k) = (if t = k then 1 else 0) - (if i = k then 1 else 0))
    (v w : V) {z : Word → ℝ}
    (hz : cup (u x) (velocity hu v) (velocity hu w) = diff z) :
    surfaceFunctional hu R (fun a ha => (hp a ha).peripheral) w v =
      ∑ t, residue (u x) (velocity hu v) (velocity hu w) z (ConjClasses.mk (P.generator t)) :=
  (surface_residues hu R _ v w hz).trans (peripheral_total R hp he hχ _)

theorem peripheral_twist (hu : Regular u x) (R : Cut D j)
    (hp : ∀ a ∈ ends R, ForwardEnd P a) (he : (ends R).length = n)
    (hχ : ∀ t i : Fin n, ∃ χ : Word → ℝ, (∀ a b, χ (a * b) = χ a + χ b) ∧
      ∀ k, χ (P.generator k) = (if t = k then 1 else 0) - (if i = k then 1 else 0))
    {v : V} (hv : ∃ M, velocity hu v = Goldman.tangent F (u x) j + cob (u x) M)
    (w : V) {z : Word → ℝ}
    (hz : cup (u x) (velocity hu w) (velocity hu v) = diff z) :
    (∑ t, residue (u x) (velocity hu w) (velocity hu v) z (ConjClasses.mk (P.generator t))) =
      fderiv ℝ (cuff D j ∘ (Z₀)) x w :=
  (surface_peripheral hu R hp he hχ w v hz).symm.trans (twist_surface F hu R _ hv w)

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
