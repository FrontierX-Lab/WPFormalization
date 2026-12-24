import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereManyBase

/-! Updating a single nonzero displacement preserves the simultaneous motion. -/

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


theorem patch_update {ι : Type} [Fintype ι] {φ ψ : ι → ℂ → ℂ} (l : ι)
    (hd : ∀ w, ∃ j, ∀ k, k ≠ j → φ k =ᶠ[𝓝 w] 0)
    (ha : ∀ j, j ≠ l → ψ j = φ j)
    (hb : ∀ w, φ l w = 0 → ψ l w = 0)
    {t : ι → ℂ} (e e' : ℂ ≃ₜ ℂ)
    (he : ∀ z, e z = z + t l * φ l z) (he' : ∀ z, e' z = z + t l * ψ l z)
    {u v : ℂ} (hu : u + t l * φ l u = v + t l * ψ l v) :
    u + finitePatches φ t u = v + finitePatches ψ t v := by
  classical
  by_cases hv : u = v
  · subst v
    apply congrArg (u + ·)
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j = l
    · subst j
      exact add_left_cancel hu
    rw [ha j hj]
  have hx : φ l u ≠ 0 := by
    intro hh
    apply hv
    apply e'.injective
    rw [he',he',← hu,hb _ hh,hh]
  have hy : φ l v ≠ 0 := by
    intro hh
    apply hv
    apply e.injective
    rw [he,he,hu,hb _ hh,hh]
  have ho (w : ℂ) (hw : φ l w ≠ 0) (j : ι) (hj : j ≠ l) : φ j w = 0 := by
    obtain ⟨k,hk⟩ := hd w
    have hkl : l = k := by
      by_contra hn
      exact hw ((hk l hn).self_of_nhds)
    exact (hk j (hj.trans_eq hkl)).self_of_nhds
  unfold finitePatches
  rw [Finset.sum_eq_single l (fun j _ hj => by rw [ho u hx j hj,mul_zero]) (by simp),
    Finset.sum_eq_single l (fun j _ hj => by rw [ha j hj,ho v hy j hj,mul_zero]) (by simp)]
  exact hu

end Many
end Sphere
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
