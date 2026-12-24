import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowZSmooth
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereManyMetric

/-! Reading the area density for a marked universal cover in arbitrary genus. -/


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

local notation "𝔻₀" => Metric.ball (0 : ℂ) 1

open WP.V5.GenuineChildCut WP.V5.Local.BorderedWP WP.V5.Local.WPSource
open WP.Geometry.Cohomology Physical Pieces

namespace Path

variable {g n : ℕ} {h : 2 < 2 * g + n}
local notation "V" => RealModel (WP.dimension g n)
local notation "Y" => Model (WP.dimension g n)
local notation "c₀" => complexify (WP.dimension g n)
variable {i : Index (families h)}
local notation "Y₀" u:max => Pieces.curve (domains h) i (c₀ u)

local notation "Rₙ" => actualWPReference g n h
local notation "Pₙ" => actualWPPeripheral g n h
local notation "Raw" => MarkedRepresentation Pₙ 0
local notation "SL₂" => SL(2, ℝ)
local notation "Cₛ" => CompleteSurface (Subtype.val (Rₙ))
local notation "π₀" => referenceProjection (Rₙ)
local notation "Uₙ" => StableMarkedCurveFamily G₀ g n

open Physical.Holonomy Physical.Holonomy.Goldman Physical.Holonomy.Goldman.Periods
open Origin WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal WP.V5.Local.Statements
open SmoothCurves Leading.Fixed Leading.Fixed.Full MeasureTheory

open Variation Physical.Liouville

local notation "base₁" => StableMarkedFamilyOver.family (Pieces.family (domains h) i)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base₁)
local notation "X₀" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable base₁)

local notation "Wₙ" => Deck (Subtype.val (Rₙ))
variable {x : RealModel (WP.dimension g n)}
    [Smooth ((domains h).curve i (complexify (WP.dimension g n) x)).prestable.projection]
    (flow : MarkedFlow h i x)


open Pieces.Moving Pieces.Moving.FibreIntegral
local notation "X" => Surface h (Y₀ x)
local notation "a₀" => c₀ x
local notation "above₀" => Variation.above (hr := h) (j := i) (x := a₀)
local notation "place" => Point X₀
local notation "germ" => System.FamilyGerm (P := domains h) (j := i)
variable {z w : ℂ}
variable {B : Model (WP.dimension g n) × ℂ →
    Point ((domains h).family i).family.prestable.curve}
  {t : Point ((domains h).family i).family.prestable.curve → Model (WP.dimension g n) × ℂ}
  {a : Model (WP.dimension g n) × ℂ → ℂ}

variable {B' : Model (WP.dimension g n) × ℂ →
    Point ((domains h).family i).family.prestable.curve}
  {t' : Point ((domains h).family i).family.prestable.curve → Model (WP.dimension g n) × ℂ}
  {a' : Model (WP.dimension g n) × ℂ → ℂ} {z' : ℂ}
open Surface.Sphere

open WP.V5.Spectral.FilledWeightCocycle
open Physical.Holonomy.Goldman.Periods.Reflection
open scoped Matrix.Norms.Elementwise
local notation "Jₙ" => Hermitian.J (WP.dimension g n)
variable {D : StableMarkedCurveFamily (Spec (CommRingCat.of ℂ)) g n}
  [Smooth D.prestable.projection] {U : ℍ ≃ₜ ℍ}
variable {E : CompleteSurface (actualWPReference g n h).val ≃ₜ Surface h D}
  (V₀ : UniformizesCurves h)
local notation "Γ₀" => linearGroup (markedImage (Classical.choose (V₀ D)))
local notation "π₁" => WP.Geometry.HyperbolicModel.OrbitSurface.projection (Γ₀)

theorem BasedPlane.read (hb : BasedPlane h D E U) :
    ∃ A : SL₂, ∀ z, develop h V₀ D (E (π₀ (U.symm z))) = oldPoint Γ₀ (π₁ (A • z)) := by
  let K := develop h V₀ D
  let L := E.trans K.toHomeomorph
  have he : range (oldPoint Γ₀) = range (L ∘ π₀) := by
    ext y
    change Ordinary (markedImage (V₀ D).choose) y ↔ y ∈ range (L ∘ π₀)
    rw [ordinary_iff, ← reference_range (Pₙ) L y]
    have hh (j) : L (referenceCentre (Pₙ) j) = markedCentre (V₀ D).choose j := by
      change develop h V₀ D (E (referenceCentre (Pₙ) j)) = _
      rw [hb.1, develop_mark]
    simp only [hh]
  obtain ⟨H, hh⟩ := plane_range (π₁) (oldPoint Γ₀) (reference_cover (Rₙ) L)
    (OrbitSurface.projection_isCoveringMap Γ₀) (OrbitSurface.projection_surjective Γ₀)
    (oldPoint_isOpenEmbedding Γ₀).isEmbedding he
  have hk : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (K ∘ (E ∘ π₀) ∘ U.symm) :=
    (K.contMDiff.of_le (by simp)).comp hb.2
  obtain ⟨a, ha⟩ := marked_rigid Γ₀ (U.symm.trans H) _ hk fun z => hh (U.symm z)
  obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective a
  refine ⟨A, fun z => ?_⟩
  have hw : H (U.symm z) = A • z := (ha z).trans (by rw [← hA]; rfl)
  exact (hh (U.symm z)).trans (by rw [hw])

theorem BasedPlane.reads (V₀ : UniformizesCurves h) {D : Uₙ}
    [Smooth D.prestable.projection] {E : Cₛ ≃ₜ Surface h D} {U : ℍ ≃ₜ ℍ}
    (hb : BasedPlane h D E U) (f : ℂ → Surface h D) (g : ℂ → ℍ)
    {p : ℂ} {r : ℝ} (hg : PullMetric r (fun z => ↑(g z)) p)
    (hd : ∀ᶠ z in 𝓝 p, DifferentiableAt ℂ (fun w => (g w : ℂ)) z)
    (he : ∀ᶠ z in 𝓝 p, f z = E (π₀ (U.symm (g z)))) :
    ReadsArea (develop h V₀ D ∘ f) p r := by
  obtain ⟨A, ha⟩ := hb.read V₀
  refine ⟨_, mobius_pull A hg, ?_⟩
  filter_upwards [hd, he] with w hw hv
  refine ⟨(mobius_derivative A (z := g w) (g w).im_pos).1.comp w hw,
    A • g w, ?_, ?_⟩
  · rw [Function.comp_apply, mobiusComplex, UpperHalfPlane.ofComplex_apply]
  rw [Function.comp_apply, hv, ha]



end Path
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
