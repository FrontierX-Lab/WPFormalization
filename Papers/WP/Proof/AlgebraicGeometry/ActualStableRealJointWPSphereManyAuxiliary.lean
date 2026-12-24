import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereManyBase

/-! Changing a single displacement near an ordinary point. -/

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

namespace Many

variable {n : ℕ} {hₙ : 2 < 2 * 0 + n}
local notation "V" => RealModel (WP.dimension 0 n)
local notation "Y" => Model (WP.dimension 0 n)
local notation "c₀" => complexify (WP.dimension 0 n)
variable {i : Index (families hₙ)}
local notation "Y₀" u:max => Pieces.curve (domains hₙ) i (c₀ u)

local notation "Rₙ" => actualWPReference 0 n hₙ
local notation "Pₙ" => actualWPPeripheral 0 n hₙ
local notation "Raw" => MarkedRepresentation Pₙ 0
local notation "SL₂" => SL(2, ℝ)
local notation "Cₛ" => CompleteSurface (Subtype.val (Rₙ))
local notation "π₀" => referenceProjection (Rₙ)
local notation "Uₙ" => StableMarkedCurveFamily G₀ 0 n
local notation "Iₙ" => Fin (n - 3)

open Physical.Holonomy Physical.Holonomy.Goldman Physical.Holonomy.Goldman.Periods
open Origin WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal WP.V5.Local.Statements
open SmoothCurves Leading.Fixed Leading.Fixed.Full MeasureTheory

local notation "Wₙ" => Deck (Subtype.val (Rₙ))
variable {x : RealModel (WP.dimension 0 n)}
    [Smooth ((domains hₙ).curve i (complexify (WP.dimension 0 n) x)).prestable.projection]
    (flow : MarkedFlow hₙ i x)
open Pieces.Moving Pieces.Moving.FibreIntegral Physical.Liouville


theorem MarkedFlow.auxiliary (h : MarkedFlow.Control hₙ i flow) (w : ℂ) :
    ∃ (l : Iₙ) (ψ : Iₙ → ℂ → ℂ),
      (∀ k, HasCompactSupport (ψ k)) ∧ (∀ k, ContDiff ℝ 1 (ψ k)) ∧
      (∀ k, ψ k =ᶠ[𝓝 (flow.affineDisk 0)] 0) ∧ (∀ k, ψ k =ᶠ[𝓝 (flow.affineDisk w)] 0) ∧
      (∀ z, ∃ j, ∀ k, k ≠ j → ψ k =ᶠ[𝓝 z] 0) ∧
      (∀ k, k ≠ l → ψ k = flow.φ k) ∧ (∀ y, flow.φ l y = 0 → ψ l y = 0) ∧
      ∀ z, z ∉ range flow.affineBase → flow.φ l z = ψ l z := by
  let U := (range (marked hₙ (C := Y₀ x)))ᶜ
  let a := loc hₙ (Y₀ x) false
  have hu : IsOpen (a ⁻¹' U) :=
    (finite_range _).isClosed.isOpen_compl.preimage (loc_analytic hₙ _ false).continuous
  have hw : flow.affineDisk w ∈ a ⁻¹' U := by
    rintro ⟨j, hj⟩
    exact flow.affine_free w j hj.symm
  obtain ⟨r, hr, hd⟩ := Metric.isOpen_iff.mp hu _ hw
  let χ : ContDiffBump (flow.affineDisk w) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  obtain ⟨l, hl⟩ := flow.disjoint (flow.affineDisk w)
  let ψ := fun k z => flow.φ k z * (if k = l then 1 - (χ z : ℂ) else 1)
  have hk (k) (hkl : k ≠ l) : ψ k = flow.φ k := by
    funext z
    simp [ψ,hkl]
  have hz (k) (z) (h' : flow.φ k =ᶠ[𝓝 z] 0) : ψ k =ᶠ[𝓝 z] 0 := by
    filter_upwards [h'] with y hy
    simp [ψ,hy]
  refine ⟨l,ψ,fun k => (h.1 k).mul_right,?_,fun k => hz k _ (flow.germ k),?_,?_,hk,?_,?_⟩
  · intro k
    by_cases hkl : k = l
    · subst k
      simp only [ψ, ite_true]
      exact (h.2.1 l).mul (contDiff_const.sub (Complex.ofRealCLM.contDiff.comp χ.contDiff))
    rw [hk k hkl]
    exact h.2.1 k
  · intro k
    by_cases hkl : k = l
    · subst k
      filter_upwards [closedBall_mem_nhds (flow.affineDisk w) χ.rIn_pos] with z hz'
      simp [ψ,χ.one_of_mem_closedBall hz']
    exact hz k _ (hl k hkl)
  · intro z
    obtain ⟨j,hj⟩ := flow.disjoint z
    exact ⟨j,fun k h' => hz _ _ (hj k h')⟩
  · intro y hy
    simp [ψ,hy]
  intro z hy
  have ht : χ.rOut ≤ dist z (flow.affineDisk w) := by
    by_contra! ht
    apply hy
    exact (flow.base_range z).mpr fun j hj => hd (mem_ball.mpr ht) ⟨j, hj.symm⟩
  simp [ψ, χ.zero_of_le_dist ht]

end Many
end Sphere
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
