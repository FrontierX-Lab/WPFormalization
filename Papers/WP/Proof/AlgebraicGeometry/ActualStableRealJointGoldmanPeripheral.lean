import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanFixedTrace

/-! Every signed peripheral loop of a regular family admits an adjoint primitive. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n

variable {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : BorderedWP.ClassicalFNCoordinates D L)


variable {M : WPSource.GeometricMarkingGroup P}
  {C : BorderedWP.InversePrecompositionAction P L M}

open SmoothCurves WPSource
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal

open scoped MatrixGroups
open WP.V5.Local.BasedCarrier WP.V5.Local.BorderedWP.TraceCoordinates
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.V5.Stage1.MarkedPantsFamilyProposal WP.V5.Task2.CriticalMoving
open WP.V5.Spectral.ParabolicPairProof

namespace Holonomy
local notation "axialDiagonal" => WP.Geometry.HyperbolicModel.Axial.diagonal
local notation "SL₂" => SL(2, ℝ)
local notation "Raw" => BorderedWP.MarkedRepresentation P L
local notation "X₀" => BorderedWP.MarkedClass P L
local notation "L₀" => (Fin (pantsDimension g n) → ℝ)

namespace Goldman
namespace Periods
open scoped Matrix.Norms.Elementwise



local notation "Word" => Deck G.val
local notation "Co" => (Deck G.val → Mat)



open Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP



variable {hr} {N : Scalar hr L} {i : Index (families hr)}
    {x : RealModel (WP.dimension g n)}
    {u : RealModel (WP.dimension g n) → BorderedWP.MarkedRepresentation P L}
    {hu : Regular u x}
    (S : Relative.Symbol (Physical.Liouville.weight N i) (complexify (WP.dimension g n) x))
    {φ : S.Index → Model (WP.dimension g n) × ℂ → ℝ}

local notation "c₀" => complexify (WP.dimension g n)
local notation "J₀" => Hermitian.J (WP.dimension g n)


open Origin Observation
local notation "Slots" => Fin (2 * WP.dimension g n)
local notation "Z₀" => BorderedWP.toMarkedClass ∘ u


def Peripheral (P : PeripheralSystem G.val n) (b : Word) : Prop :=
  ∃ (i : Fin n) (d : Word), b = d * P.generator i * d⁻¹ ∨ b = d * (P.generator i)⁻¹ * d⁻¹

theorem peripheral_nontrivial {b : Word} (hb : Peripheral P b) (ρ : Raw) :
    ρ.val.hom b ≠ 1 := by
  intro h
  have h₁ : b = 1 := ρ.property.faithful (h.trans ρ.val.hom.map_one.symm)
  obtain ⟨i,d,hb|hb⟩ := hb
  · apply (P.primitive i).1
    rw [hb] at h₁
    exact mul_left_cancel (a := d) (by simpa using mul_inv_eq_one.mp h₁)
  apply (P.primitive i).1
  rw [hb] at h₁
  apply inv_eq_one.mp
  exact mul_left_cancel (a := d) (by simpa using mul_inv_eq_one.mp h₁)

theorem fixed_trace_deriv {f : ℝ → ℝ} {p c : ℝ} (hd : HasDerivAt f p 0)
    (hc : 0 < c) (he : ∀ᶠ t in 𝓝 (0 : ℝ), |f t| = c) : p = 0 := by
  have hn : f 0 ≠ 0 := abs_pos.mp (he.self_of_nhds.symm ▸ hc)
  have hz : HasDerivAt (fun t => f t ^ 2) 0 0 := by
    apply (hasDerivAt_const (0 : ℝ) (c ^ 2)).congr_of_eventuallyEq
    filter_upwards [he] with t ht
    rw [← ht,sq_abs]
  have hh := (hd.pow 2).unique hz
  norm_num at hh
  exact hh.resolve_left hn

theorem peripheral_jet {b : Word} (hb : Peripheral P b)
    {γ : ℝ → Raw} {U : Mat} (h : Jet (fun t => (γ t).val.hom b) U) :
    ∃ X, U = cob (γ 0) X b := by
  have hn := peripheral_nontrivial hb (γ 0)
  obtain ⟨i,hi⟩ := hb
  obtain ⟨A,he,hd⟩ := h
  have h₀ : proj (A 0) = (γ 0).val.hom b := he.self_of_nhds
  rw [← h₀] at hn
  simp only [cob,← h₀]
  apply jet_cob
  apply tangent_orbit _ _ hn
  · refine fixed_trace_deriv ((hd 0 0).add (hd 1 1))
      (mul_pos zero_lt_two (Real.cosh_pos (L i / 2))) ?_
    filter_upwards [he] with t ht
    simpa only [Matrix.trace_fin_two,Pi.add_apply] using peripheral_abs_trace (γ t) i b hi (A t) ht
  have ht := ((hd 0 0).mul (hd 1 1)).sub ((hd 0 1).mul (hd 1 0))
  have hz : HasDerivAt (fun t => A t 0 0 * A t 1 1 - A t 0 1 * A t 1 0) 0 0 := by
    apply (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq
    exact Eventually.of_forall fun t => (Matrix.det_fin_two (A t).val).symm.trans (A t).property
  exact ht.unique hz

theorem peripheral_velocity (hu : Regular u x) (v : V) {b : Word} (hb : Peripheral P b) :
    ∃ X, velocity hu v b = cob (u x) X b := by
  have h := velocity_along hu (Liouville.ray x v) (ray_zero _ _) (ray_derivative _ _ _) b
  simpa only [Function.comp_apply,ray_zero] using peripheral_jet hb h

variable {j : Fin (WP.dimension g n)}

theorem peripheral_ends (hu : Regular u x) (v : V) (R : Cut D j)
    (hp : ∀ b ∈ ends R, Peripheral P b) :
    ∃ X, EndCondition (u x) (ends R) (velocity hu v) X := by
  have hh (b : Word) : ∃ X, b ∈ ends R → velocity hu v b = cob (u x) X b := by
    by_cases h : b ∈ ends R
    · obtain ⟨X,hX⟩ := peripheral_velocity hu v (hp b h)
      exact ⟨X,fun _ => hX⟩
    exact ⟨0,fun h' => (h h').elim⟩
  choose X hX using hh
  exact ⟨X,hX⟩

end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
