import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereManyBase
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereMarkedMetric

/-! Every anchored plane reads the native hyperbolic metric. -/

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

open WP.V5.Spectral.FilledWeightCocycle
open Physical.Holonomy.Goldman.Periods.Reflection
open scoped Matrix.Norms.Elementwise
local notation "Jₙ" => Hermitian.J (WP.dimension 0 n)

variable {D : StableMarkedCurveFamily (Spec (CommRingCat.of ℂ)) 0 n}
  [Smooth D.prestable.projection] {U : ℍ ≃ₜ ℍ}
variable {E : CompleteSurface (actualWPReference 0 n hₙ).val ≃ₜ Surface hₙ D}
  (V₀ : UniformizesCurves hₙ)
local notation "Γ₀" => linearGroup (markedImage (Classical.choose (V₀ D)))
local notation "π₁" => WP.Geometry.HyperbolicModel.OrbitSurface.projection (Γ₀)

theorem BasedPlane.read (h : BasedPlane hₙ D E U) :
    ∃ A : SL₂, ∀ z, develop hₙ V₀ D (E (π₀ (U.symm z))) = oldPoint Γ₀ (π₁ (A • z)) := by
  let K := develop hₙ V₀ D
  let L := E.trans K.toHomeomorph
  have he : range (oldPoint Γ₀) = range (L ∘ π₀) := by
    ext y
    change Ordinary (markedImage (V₀ D).choose) y ↔ y ∈ range (L ∘ π₀)
    rw [ordinary_iff, ← reference_range (Pₙ) L y]
    have hh (j) : L (referenceCentre (Pₙ) j) = markedCentre (V₀ D).choose j := by
      change develop hₙ V₀ D (E (referenceCentre (Pₙ) j)) = _
      rw [h.1, develop_mark]
    simp only [hh]
  obtain ⟨H, hh⟩ := plane_range (π₁) (oldPoint Γ₀) (reference_cover (Rₙ) L)
    (OrbitSurface.projection_isCoveringMap Γ₀) (OrbitSurface.projection_surjective Γ₀)
    (oldPoint_isOpenEmbedding Γ₀).isEmbedding he
  have hk : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (K ∘ (E ∘ π₀) ∘ U.symm) :=
    (K.contMDiff.of_le (by simp)).comp h.2
  obtain ⟨a, ha⟩ := marked_rigid Γ₀ (U.symm.trans H) _ hk fun z => hh (U.symm z)
  obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective a
  refine ⟨A, fun z => ?_⟩
  have hw : H (U.symm z) = A • z := (ha z).trans (by rw [← hA]; rfl)
  exact (hh (U.symm z)).trans (by rw [hw])

theorem BasedPlane.reads (V₀ : UniformizesCurves hₙ) {D : Uₙ}
    [Smooth D.prestable.projection] {E : Cₛ ≃ₜ Surface hₙ D} {U : ℍ ≃ₜ ℍ}
    (h : BasedPlane hₙ D E U) (f : ℂ → Surface hₙ D) (g : ℂ → ℍ)
    {p : ℂ} {r : ℝ} (hg : PullMetric r (fun z => ↑(g z)) p)
    (hd : ∀ᶠ z in 𝓝 p, DifferentiableAt ℂ (fun w => (g w : ℂ)) z)
    (he : ∀ᶠ z in 𝓝 p, f z = E (π₀ (U.symm (g z)))) :
    ReadsArea (develop hₙ V₀ D ∘ f) p r := by
  obtain ⟨A, ha⟩ := h.read V₀
  refine ⟨_, mobius_pull A hg, ?_⟩
  filter_upwards [hd, he] with w hw hv
  refine ⟨(mobius_derivative A (z := g w) (g w).im_pos).1.comp w hw,
    A • g w, ?_, ?_⟩
  · rw [Function.comp_apply, mobiusComplex, UpperHalfPlane.ofComplex_apply]
  rw [Function.comp_apply, hv, ha]


end Many
end Sphere
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
