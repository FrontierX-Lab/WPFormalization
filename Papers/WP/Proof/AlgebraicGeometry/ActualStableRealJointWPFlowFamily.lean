import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowProtect
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereManyControl

/-! One reference, local holomorphic anchors, and the actual developed family. -/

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

variable {g n : ℕ} (h : 2 < 2 * g + n)
local notation "V" => RealModel (WP.dimension g n)
local notation "Y" => Model (WP.dimension g n)
local notation "c₀" => complexify (WP.dimension g n)
variable (i : Index (families h))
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
local notation "A" y:max => above (hr := h) (j := i) (x := y)

theorem based_family (x : V) (hx : x ∈ smoothOpen h i) :
    let _ := hx.2
    ∃ (E : Cₛ ≃ₜ Surface h (Y₀ x)) (r : V → Raw) (F : ℍ ≃ₜ ℍ) (L : V → ℍ ≃ₜ ℍ) (b : ℍ)
      (r₀ : Raw) (S : System (Drop.forget h) (Y₀ x)) (G : Y → Surface h (Y₀ x) → Point X₀),
      Equivariant h F r₀ ∧ IsotopicToIdentity F ∧ BasedPlane h (Y₀ x) E F ∧
      Travels hx.1 S Finset.univ G ∧ Quiet S (E (π₀ (F.symm b))) ∧
      ∀ᶠ y in 𝓝 x, Equivariant h (L y) (r y) ∧
        ∃ (_ : Smooth (Y₀ y).prestable.projection) (J : Surface h (Y₀ x) ≃ₜ Surface h (Y₀ y)),
          UniformizedBy h (Y₀ y) (r y) ∧ BasedPlane h (Y₀ y) (E.trans J) (L y) ∧
          ∀ u, (A(c₀ y)) (J u) = G (c₀ y) u := by
  classical
  let _ := hx.2
  obtain ⟨E,z,r₀,F,hz,hE,hf,ho,he⟩ := start h (Y₀ x)
  obtain ⟨S,hS,hS'⟩ := protective (E (π₀ z))
  obtain ⟨G,a,hG,_,_,hm⟩ := family hx.1 S
  have ha := positive_at hx.1 S G hG hS
  have hb : ∀ᶠ y in 𝓝 (c₀ x), ∀ j, ∀ [Smooth ((domains h).curve i y).prestable.projection]
      (J : Surface h (Y₀ x) ≃ₜ Surface h ((domains h).curve i y)),
      (∀ v, (A y) (J v) = G y v) → PositiveGerm J (marked h j) :=
    eventually_all.mpr (fun j => positive_at hx.1 S G hG (hS' j))
  let W (y : V) (r : Raw) (L : ℍ ≃ₜ ℍ) := Equivariant h L r ∧
    ∃ (_ : Smooth (Y₀ y).prestable.projection) (J : Surface h (Y₀ x) ≃ₜ Surface h (Y₀ y)),
      UniformizedBy h (Y₀ y) r ∧ BasedPlane h (Y₀ y) (E.trans J) L ∧
      ∀ u, (A(c₀ y)) (J u) = G (c₀ y) u
  have hg : ∀ᶠ y in 𝓝 x, ∃ r L, W y r L := by
    have ht := (c₀).continuous.tendsto x
    filter_upwards [ht.eventually (Patch.smooth_near hx.1 hx.2),ht.eventually hm,
      ht.eventually ha,ht.eventually hb] with y hy hy' h₁ h₂
    let _ := hy.2
    obtain ⟨J,hJ,hJ'⟩ := hy'
    have he' (j) : E.trans J (referenceCentre Pₙ j) = marked h j := by
      rw [Homeomorph.trans_apply,he.1,hJ']
    have hs (w) (hp : PositiveGerm E w) (hq : PositiveGerm J (E w)) :
        PositiveGerm (E.trans J) w := by
      filter_upwards [hp,E.continuous.continuousAt.eventually hq] with v hv hv'
      exact hv'.comp v hv
    obtain ⟨r,L,hu,_,hk,hl⟩ := based h (Y₀ y) (E.trans J) he' (hs _ hz (h₁ J hJ))
      (fun j => hs _ (hE j) (by rw [he.1]; exact h₂ j J hJ))
    exact ⟨r,L,hu,hy.2,J,hl,hk,hJ⟩
  choose r L hl using fun y => show ∃ r L, (∃ r' L', W y r' L') → W y r L from by
    by_cases hu : ∃ r' L', W y r' L'
    · exact ⟨hu.choose,hu.choose_spec.choose,fun _ => hu.choose_spec.choose_spec⟩
    exact ⟨r₀,F,fun h' => (hu h').elim⟩
  exact ⟨E,r,F,L,F z,r₀,S,G,hf,ho,he,hG,by rw [F.symm_apply_apply]; exact hS,
    hg.mono fun y h => hl y h⟩

end Path
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
