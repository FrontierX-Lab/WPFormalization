import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanLineCoefficient

/-! The negative Laplacian fixes the full Levi pairing with the oriented FN Jacobian. -/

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

open SmoothCurves

variable {d : ℕ}

local notation "J₀" => SmoothCurves.rotation
local notation "e₀" => horizontal (WP.dimension g n)
local notation "r₀" => SmoothCurves.rotation (WP.dimension g n) (horizontal (WP.dimension g n))

def leviCoefficient (f : RealModel d → ℝ) (x : RealModel d) : ℝ :=
  let H := fderiv ℝ (fderiv ℝ f) x
  let v := horizontal d
  let w := J₀ d v
  (-(4 * Real.pi)⁻¹) * (H v v + H w w)

def fnJacobian (m : V → X₀) (x : V) : ℝ :=
  ∑ j, (fderiv ℝ (cuff D j ∘ m) x e₀ * angleVelocity F m x r₀ j -
    fderiv ℝ (cuff D j ∘ m) x r₀ * angleVelocity F m x e₀ j)

variable {N : Scalar hr L} {i : Index (families hr)}

theorem levi_coefficient (hx : x ∈ smoothOpen hr i) :
    N.levi i x e₀ r₀ = leviCoefficient (N.value i) x := by
  simp only [Scalar.levi, leviCoefficient, second_directional _ _ (N.smooth i x hx)]
  simp only [rotation_two, map_neg]
  ring

def leviDual (N : Scalar hr L) (i : Idx) (hx : x ∈ smoothOpen hr i) (v : V) :
    Module.Dual ℝ V where
  toFun := N.levi i x v
  map_add' w y := by
    simp only [Scalar.levi, second_directional _ _ (N.smooth i x hx)]
    simp only [map_add, _root_.add_apply]
    ring
  map_smul' a w := by
    simp only [Scalar.levi, second_directional _ _ (N.smooth i x hx)]
    simp only [map_smul,
      _root_.smul_apply, RingHom.id_apply, smul_eq_mul]
    ring

theorem levi_signed (hd : d₀ = 1) (hx : x ∈ smoothOpen hr i)
    (hp : 0 < leviCoefficient (N.value i) x)
    (he : leviCoefficient (N.value i) x = fnJacobian F m x) :
    N.Positive i x ∧ ∀ v w, N.levi i x v w = cuffPairing F m x v w := by
  let B := leviDual N i hx
  have hs (v w : V) : B v w = -B w v := by
    change N.levi i x v w = -N.levi i x w v
    unfold Scalar.levi
    ring
  have hB : B e₀ r₀ = leviCoefficient (N.value i) x := levi_coefficient hx
  exact ⟨line_skew_positive hd B hs (hp.trans_eq hB.symm),
    line_skew_unique hd B (cuffFunctional F m x) hs (cuff_skew F m x) (hB.trans he)⟩

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
