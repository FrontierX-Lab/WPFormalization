import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereOrientationDeterminant

/-! A labelled fourth point determines and is determined by its actual moduli point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
local notation "G₀" => Spec (CommRingCat.of ℂ)

namespace Surface

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicBoundary
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open Physical.Holonomy.Goldman.Periods.Filling
open Physical.Holonomy.Goldman.Periods.Filling.Developing
open WP.Analysis.PlanarRegularity WP.Analysis.PlanarRegularity.Beltrami
open scoped UpperHalfPlane MatrixGroups
open IsManifold Set
namespace Sphere

local notation "𝔻₀" => Metric.ball (0 : ℂ) 1

open WP.V5.GenuineChildCut WP.V5.Local.BorderedWP WP.V5.Local.WPSource
open WP.Geometry.Cohomology Physical Pieces
local notation "h₄" => (of_decide_eq_true rfl : 2 < 2 * 0 + 4)
local notation "V" => RealModel (WP.dimension 0 4)
local notation "c₀" => complexify (WP.dimension 0 4)
variable (i : Index (families h₄))
local notation "Y₀" u:max => Pieces.curve (domains h₄) i (c₀ u)


local notation "R₄" => actualWPReference 0 4 h₄
local notation "P₄" => actualWPPeripheral 0 4 h₄
local notation "Raw" => MarkedRepresentation P₄ 0
local notation "SL₂" => SL(2, ℝ)

open Physical.Holonomy Physical.Holonomy.Goldman Physical.Holonomy.Goldman.Periods
open Origin WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal WP.V5.Local.Statements
local notation "F₄" => actualWPStableFN 0 4 h₄ 0 (fun _ => le_rfl)
local notation "X₄" => MarkedClass P₄ 0
local notation "C₄" => actualBorderedInversePrecompositionAction P₄ 0
  (actualGeometricMarkingGroup P₄)

open SmoothCurves Leading.Fixed Leading.Fixed.Full
local notation "D₄" => actualWPPants 0 4 h₄
local notation "e₄" => horizontal 1
local notation "r₄" => SmoothCurves.rotation 1 (horizontal 1)


open WP.Topology.PlanarJordanBridge
open scoped Real
local notation "A₀" => ℝ × ℝ
local notation "Fᵢ" => intrinsicFN (F₄)
local notation "Y" => Model (WP.dimension 0 4)
local notation "h₃" => (of_decide_eq_true rfl : 2 < 2 * 0 + 3)
local notation "J₄" => SmoothCurves.rotation 1
local notation "B₃" => StableMarkedCurveFamily G₀ 0 3
local notation "S₀" => (Set.prod (Ioc (0 : ℝ) (1 / 2)) (Icc (0 : ℝ) 1))
local notation "A₁" => (Set.prod (Ioo (0 : ℝ) (1 / 2)) (Ioo (0 : ℝ) 1))

open Monodromy

local notation "GQ" => genusZero_moduli h₄
local notation "FQ" => coords (Fᵢ)
local notation "Ω" => ({(0 : ℂ), 1} : Set ℂ)ᶜ
local notation "U₄" => StableMarkedCurveFamily G₀ 0 4
local notation "M₀" => BorderedWP.Moduli (P₄) 0

def tracks (z : ℂ) (q : X₄) : Prop :=
  ∃ (C : U₄) (h : Smooth C.prestable.projection),
    marked h₄ (3 : Fin 4) = loc h₄ C false z ∧ (GQ).proj C h = forgetMarking (P₄) 0 q

theorem tracks_iff {z w : ℂ} {q r : X₄} (h : tracks z q) (k : tracks w r) :
    forgetMarking (P₄) 0 q = forgetMarking (P₄) 0 r ↔ z = w := by
  obtain ⟨C, hc, hc', he⟩ := h
  obtain ⟨D, hd, hd', hf⟩ := k
  rw [← he, ← hf, (GQ).classify]
  constructor
  · rintro ⟨m⟩
    have ha : marked h₄ (3 : Fin 4) = loc h₄ D false z := by
      let E := analytify h₄ m
      apply (mark_value _ _ _ _).mp
      have h' := frame_natural h₄ E (marked h₄ (3 : Fin 4))
      rw [E.property, hc', loc_apply] at h'
      exact h'.symm
    exact loc_injective h₄ D false (ha.symm.trans hd')
  rintro rfl
  exact same_fourth _ _ hc' hd'

theorem fourth_realized {z : ℂ} (hz : z ∈ Ω) :
    ∃ (C : U₄) (_ : Smooth C.prestable.projection),
      marked h₄ (3 : Fin 4) = loc h₄ C false z := by
  have h₀ : z ≠ 0 := fun he => hz (Or.inl he)
  have h₁ : z ≠ 1 := fun he => hz (Or.inr he)
  let a := (![0, 1, 1 - z] : Fin 3 → ℂ)
  have ha : Function.Injective a := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [a] <;> grind
  let _ := trinion_smooth
  obtain ⟨C, hc, _, _, _, hh⟩ := normalized_realize actualStableTrinionChart a ha
  refine ⟨C, hc, ?_⟩
  simpa [normalizedFourth, a] using hh

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
