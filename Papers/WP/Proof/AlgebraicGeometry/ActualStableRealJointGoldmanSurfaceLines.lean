import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanLineGauge
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanRelativeFrame
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanPointedMirror

/-! Comparison along two tangent lines and the vanishing on the fixed set of a reflection. -/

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

variable {u u' : RealModel (WP.dimension g n) → BorderedWP.MarkedRepresentation P L}
  {x : RealModel (WP.dimension g n)} {j : Fin (WP.dimension g n)}
  {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass P L}

local notation "Z₀" => BorderedWP.toMarkedClass ∘ u

theorem surface_lines (F₀ : ClassicalFNCoordinates D L)
    (hu : Regular u x) (hs : Regular u' x)
    (R : Cut D j) (hp : ∀ b ∈ ends R, Peripheral P b) (v w : V)
    (hv : ∀ᶠ t : ℝ in 𝓝 0, toMarkedClass (u (x + t • v)) =
      toMarkedClass (u' (x + t • v)))
    (hw : ∀ᶠ t : ℝ in 𝓝 0, toMarkedClass (u (x + t • w)) =
      toMarkedClass (u' (x + t • w))) :
    surfaceFunctional hs R hp w v = surfaceFunctional hu R hp w v := by
  obtain ⟨a,ha,he⟩ := line_gauge F₀ j hu hs
  obtain ⟨p,hp'⟩ := line_velocity hu hs ha v (he v hv)
  obtain ⟨q,hq'⟩ := line_velocity hu hs ha w (he w hw)
  have h₀ := (he v hv).self_of_nhds
  simp only [zero_smul,add_zero] at h₀
  exact relative_frame R h₀ (velocity_cocycle hu v)
    (peripheral_ends hu w R hp).choose_spec (peripheral_ends hs v R hp).choose_spec
    (peripheral_ends hs w R hp).choose_spec (velocity_cocycle hs w) hp' hq'

open WP.V5.Local.ConformalWitness.ScreenedFiniteCap

namespace Reflection

theorem fixed_lines (F₀ : ClassicalFNCoordinates D L) (hn : 0 < n)
    (e : MulAut (Deck G.val))
    (he : ∀ i, IsConj (P.generator i)⁻¹ (e (P.generator i)))
    (h : ∀ z a, (u' z).val.hom a = reflectingPSL ((u z).val.hom (e a)))
    (hu : Regular u x) (R : Cut D j) (hp : ∀ b ∈ ends R, Peripheral P b) (v w : V)
    (hv : ∀ᶠ t : ℝ in 𝓝 0, toMarkedClass (u (x + t • v)) =
      toMarkedClass (u' (x + t • v)))
    (hw : ∀ᶠ t : ℝ in 𝓝 0, toMarkedClass (u (x + t • w)) =
      toMarkedClass (u' (x + t • w))) :
    surfaceFunctional hu R hp w v = 0 := by
  have hs := surface_lines F₀ hu (mirror_regular e h hu) R hp v w hv hw
  rw [pointed_mirror e h hn he hu R hp v w] at hs
  exact eq_zero_of_neg_eq hs

end Reflection

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
