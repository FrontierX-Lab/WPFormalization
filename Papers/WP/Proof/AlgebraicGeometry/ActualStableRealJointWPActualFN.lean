import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPExponentialDensity

/-! Ordered zero-boundary Fricke representations supply the candidate marked orbits. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open WP.Geometry.Prestable Pieces
open Collision (stable_succ dimension_succ)
open Physical.Liouville Pieces.Moving.FibreIntegral

namespace Surface

attribute [local instance] finiteType
variable {g n : ℕ} {hr : 2 < 2 * g + n}
variable {j : Index (families hr)} {x : Model (WP.dimension g n)}
    (S : System (Drop.forget hr) ((domains hr).curve j x))
    (hx : x ∈ (domains hr j).coordinates.domain)
    [Smooth ((domains hr).curve j x).prestable.projection]
    {a b : Fin S.size → Model (WP.dimension g n) × ℂ → ℂ}

local notation "χ₀" => System.familyCover S (comparisons hr) hx (dimension_succ hr)
  (atlas hr) (atlas (stable_succ hr))

open Physical.Holonomy.Goldman.Periods WP.V5.Spectral.FilledWeightCocycle
open scoped MatrixGroups

local notation "L₁" i => Patch.familyPoint (System.patch S i) (comparisons hr) hx
  (dimension_succ hr) (atlas hr) (atlas (stable_succ hr))
local notation "μ₀" => System.motion S (comparisons hr) hx (dimension_succ hr)
  (atlas hr) (atlas (stable_succ hr))

local notation "B₀" => Model (WP.dimension g n)
local notation "X₀" => Point (PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable
  (StableMarkedFamilyOver.family (Pieces.family (domains hr) j))))

open WP.V5.GenuineChildCut WP.V5.Local WP.V5.Local.FN WP.V5.Local.BorderedWP
open WP.V5.Local.Representation
local notation "P₀" => actualWPPeripheral g n hr
local notation "F₀" => actualWPStableFN g n hr 0 (fun _ => le_rfl)

abbrev CuspFamily (hr : 2 < 2 * g + n) :=
  Model (WP.dimension g n) → BorderedWP.MarkedRepresentation (actualWPPeripheral g n hr) 0

theorem fn_representatives (hr : 2 < 2 * g + n)
    (q : Model (WP.dimension g n) → PositiveFNDomain g n) :
    ∃ ρ : CuspFamily hr, ∀ y, (F₀).chart (toMarkedClass (ρ y)) = q y := by
  have h (y : B₀) : ∃ ρ : BorderedWP.MarkedRepresentation P₀ 0,
      toMarkedClass ρ = (F₀).chart.symm (q y) := Quot.exists_rep _
  choose ρ hρ using h
  exact ⟨ρ, fun y => (congrArg (F₀).chart (hρ y)).trans ((F₀).chart.apply_symm_apply _)⟩

def unmarkedLifts (ρ : CuspFamily hr)
    (T : ∀ y, X₀ → OrbitSurface (markedImage (ρ y))) (y : B₀) (s : X₀) : Set ℂ :=
  {z | z ∈ markedLifts ρ T y s ∧ ∀ i, s ≠ (domains hr j).coordinates.point y ≫
    ((domains hr).family j).family.prestable.marks i}

theorem unmarked_orbit (ρ : CuspFamily hr)
    (T : ∀ y, X₀ → OrbitSurface (markedImage (ρ y))) (y : B₀) :
    SingleOrbit (deckMatrices ρ) (unmarkedLifts (j := j) ρ T) y := by
  have h := marked_orbit ρ T y
  exact ⟨h.1, fun s z hz w hw => h.2 s z hz.1 w hw.1⟩

theorem unmarked_empty (ρ : CuspFamily hr)
    (T : ∀ y, X₀ → OrbitSurface (markedImage (ρ y))) (i : Fin S.size) {p : B₀ × ℂ}
    (hp : atMark S hx i p) : unmarkedLifts (j := j) ρ T p.1 ((L₁ i) p) = ∅ := by
  obtain ⟨k, hk⟩ := hp
  exact Set.eq_empty_of_forall_notMem fun _ h => h.2 k hk

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
