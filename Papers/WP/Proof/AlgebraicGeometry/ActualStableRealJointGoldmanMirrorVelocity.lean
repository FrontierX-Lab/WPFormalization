import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanMirrorMatrix

/-! Differentiating a reflected lift uses the same real adjoint action. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WP.V5.Local.ConformalWitness.ScreenedFiniteCap WPSource

namespace Physical.Holonomy.Goldman.Periods.Reflection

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
local notation "SL₂" => SL(2, ℝ)
local notation "Idx" => Index (families hr)

variable {u u' : RealModel (WP.dimension g n) → BorderedWP.MarkedRepresentation P L}
  {x : RealModel (WP.dimension g n)} {j : Fin (WP.dimension g n)}
  {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass P L}

local notation "Z₀" => BorderedWP.toMarkedClass ∘ u
local notation "Z₁" => BorderedWP.toMarkedClass ∘ u'
local notation "J₀" => UpperHalfPlane.J

theorem mirror_smooth {A : V → SL₂} (h : Entries A x) :
    Entries (mirrorSL ∘ A) x := by
  intro i j
  change ContDiffAt ℝ 1 (fun z => mirror (A z).val i j) x
  simp only [mirror_entries]
  fin_cases i <;> fin_cases j
  · exact h 0 0
  · exact (h 0 1).neg
  · exact (h 1 0).neg
  exact h 1 1

theorem mirror_derivative (A : V → SL₂) (x v : V) :
    matrixDerivative (mirrorSL ∘ A) x v = mirror (matrixDerivative A x v) := by
  ext i j
  change fderiv ℝ (fun z => mirror (A z).val i j) x v = _
  simp only [mirror_entries]
  fin_cases i <;> fin_cases j <;>
    simp [matrixDerivative]

variable (e : MulAut (Deck G.val))
  (h : ∀ z a, (u' z).val.hom a = reflectingPSL ((u z).val.hom (e a)))

include h

theorem mirror_lift (b : Word) {A : V → SL₂}
    (ha : ∀ᶠ z in 𝓝 x, proj (A z) = (u z).val.hom (e b)) :
    ∀ᶠ z in 𝓝 x, proj ((mirrorSL ∘ A) z) = (u' z).val.hom b := by
  filter_upwards [ha] with z hz
  rw [Function.comp_apply, mirror_proj, hz, h]

theorem mirror_regular (hu : Regular u x) : Regular u' x := by
  intro b
  obtain ⟨A, hA, ha⟩ := hu (e b)
  exact ⟨_, mirror_smooth hA, mirror_lift e h b ha⟩

theorem mirror_velocity (hu : Regular u x) (v : V) (b : Word) :
    velocity (mirror_regular e h hu) v b = mirror (velocity hu v (e b)) := by
  obtain ⟨A, hA, ha⟩ := hu (e b)
  rw [velocity_matrix _ b (mirror_smooth hA) (mirror_lift e h b ha), Function.comp_apply,
    mirror_inv, mirror_derivative, velocity_matrix hu _ hA ha, mirror_mul]
  rfl

end Physical.Holonomy.Goldman.Periods.Reflection

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
