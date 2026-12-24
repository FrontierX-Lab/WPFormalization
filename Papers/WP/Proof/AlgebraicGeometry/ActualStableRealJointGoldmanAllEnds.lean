import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanCutDegree

/-! Single-cuff contraction against arbitrary velocities via all positive marked ends. -/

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

theorem all_ends_sum (R : Cut D j) (hp : ∀ a ∈ ends R, ForwardEnd P a)
    (he : (ends R).length = n) (r : ConjClasses Word → ℝ) :
    ((endClasses R).map r).sum = ∑ t, r (ConjClasses.mk (P.generator t)) :=
  peripheral_total R hp he (cut_reference_character R hp he) r

theorem surface_all_ends (hu : Regular u x) (R : Cut D j)
    (hp : ∀ a ∈ ends R, ForwardEnd P a) (he : (ends R).length = n)
    (v w : V) {z : Word → ℝ}
    (hz : cup (u x) (velocity hu v) (velocity hu w) = diff z) :
    surfaceFunctional hu R (fun a ha => (hp a ha).peripheral) w v =
      ∑ t, residue (u x) (velocity hu v) (velocity hu w) z (ConjClasses.mk (P.generator t)) :=
  surface_peripheral hu R hp he (cut_reference_character R hp he) v w hz

theorem twist_all_ends (hu : Regular u x) (R : Cut D j)
    (hp : ∀ a ∈ ends R, ForwardEnd P a) (he : (ends R).length = n)
    {v : V} (hv : ∃ M, velocity hu v = Goldman.tangent F (u x) j + cob (u x) M)
    (w : V) {z : Word → ℝ}
    (hz : cup (u x) (velocity hu w) (velocity hu v) = diff z) :
    (∑ t, residue (u x) (velocity hu w) (velocity hu v) z (ConjClasses.mk (P.generator t))) =
      fderiv ℝ (cuff D j ∘ (Z₀)) x w :=
  peripheral_twist F hu R hp he (cut_reference_character R hp he) hv w hz

local notation "τ" => Goldman.tangent F

theorem contract_all_ends (hu : Regular u x) (R : Cut D j)
    (hp : ∀ a ∈ ends R, ForwardEnd P a) (he : (ends R).length = n)
    (w : V) {z : Word → ℝ}
    (hz : cup (u x) (velocity hu w) (τ (u x) j) = diff z) :
    (∑ t, residue (u x) (velocity hu w) (τ (u x) j) z (ConjClasses.mk (P.generator t))) =
      fderiv ℝ (cuff D j ∘ (Z₀)) x w := by
  have hP (a : Word) (ha : a ∈ ends R) := (hp a ha).peripheral
  obtain ⟨X,hX⟩ := peripheral_ends hu w R hP
  obtain ⟨Y,hY⟩ := turn_ends F (u x) j R hP
  obtain ⟨A,_,hA⟩ := hu.axis F j
  have hc := velocity_cocycle hu w
  have h₀ : τ (u x) j + cob (u x) 0 = τ (u x) j := by
    have h : cob (u x) 0 = 0 := by ext g; simp [cob]
    rw [h,add_zero]
  have h := contraction F R hc hX _ hA.self_of_nhds 0 (Y := Y) (by rw [h₀]; exact hY)
  rw [h₀] at h
  rw [← all_ends_sum R hp he, ← pairing_residues hc (tangent_cocycle F _ j) hz R hX hY,
    h, velocity_cuff F hu w _ _ hA.self_of_nhds]

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
