import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereManyCentre

/-! Simultaneous marked affine motions with anchored disk solutions. -/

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

variable {n : ℕ} (h : 2 < 2 * 0 + n)
local notation "V" => RealModel (WP.dimension 0 n)
local notation "Y" => Model (WP.dimension 0 n)
local notation "c₀" => complexify (WP.dimension 0 n)
variable (i : Index (families h))
local notation "Y₀" u:max => Pieces.curve (domains h) i (c₀ u)

local notation "Rₙ" => actualWPReference 0 n h
local notation "Pₙ" => actualWPPeripheral 0 n h
local notation "Raw" => MarkedRepresentation Pₙ 0
local notation "SL₂" => SL(2, ℝ)
local notation "Cₛ" => CompleteSurface (Subtype.val (Rₙ))
local notation "π₀" => referenceProjection (Rₙ)
local notation "Uₙ" => StableMarkedCurveFamily G₀ 0 n
local notation "Iₙ" => Fin (n - 3)

open Physical.Holonomy Physical.Holonomy.Goldman Physical.Holonomy.Goldman.Periods
open Origin WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal WP.V5.Local.Statements
open SmoothCurves Leading.Fixed Leading.Fixed.Full MeasureTheory

theorem based_family (hn : 4 ≤ n) (x : V) (hx : x ∈ smoothOpen h i) :
    let _ := hx.2
    ∃ (E : Cₛ ≃ₜ Surface h (Y₀ x)) (r : V → Raw) (F : ℍ ≃ₜ ℍ) (L : V → ℍ ≃ₜ ℍ) (b : ℍ) (r₀ : Raw)
      (φ : Iₙ → ℂ → ℂ) (t : V → Iₙ → ℂ),
      let G := sheet h (Y₀ x) E F b.toSL2R
      Equivariant h F r₀ ∧ BasedPlane h (Y₀ x) E F ∧
      (∀ z ∈ 𝔻₀, AnalyticAt ℂ G z ∧ deriv G z ≠ 0) ∧
      (∀ l, HasCompactSupport (φ l)) ∧ (∀ l, ContDiff ℝ 1 (φ l)) ∧
      (∀ l, AnalyticAt ℝ (fun y => t y l) x) ∧ t x = 0 ∧
      (∀ l, φ l =ᶠ[𝓝 (G 0)] 0) ∧ (∀ w, ∃ l, ∀ k, k ≠ l → φ k =ᶠ[𝓝 w] 0) ∧
      (∀ (a : Deck (Rₙ).val) (A : SL₂), Physical.Holonomy.proj A = r₀.val.hom a →
        ∀ j, G (diskOrbit b.toSL2R A b j) = G 0) ∧
      ∀ᶠ y in 𝓝 x, (∃ (_ : Smooth (Y₀ y).prestable.projection)
        (J : Surface h (Y₀ x) ≃ₜ Surface h (Y₀ y)),
        UniformizedBy h (Y₀ y) (r y) ∧ BasedPlane h (Y₀ y) (E.trans J) (L y) ∧
        ∀ z, J (loc h (Y₀ x) false z) = loc h (Y₀ y) false (z + finitePatches φ (t y) z)) ∧
        Equivariant h (L y) (r y) ∧
        LiftData G (finitePatches φ (t y)) 1
          (diskMove b.toSL2R (diskCenter F (L y) b) F (L y)) := by
  classical
  let _ := hx.2
  obtain ⟨φ, τ, hs, hc, ht, ht₀, hz, hsep, hm⟩ :=
    moving_many h i hn (c₀ x) ((valid_iff h i x).mpr hx)
  let t := fun y j => τ j (c₀ y)
  obtain ⟨E, r₀, F, he, hE, heq, hf⟩ := start h (Y₀ x)
  obtain ⟨b, hb⟩ := centred h Pₙ (Y₀ x) E F he hz
  let G := sheet h (Y₀ x) E F b.toSL2R
  have hb' := centered_zero h (Y₀ x) E F b.toSL2R b b.toSL2R_smul_I
  let W := fun y : V => (∃ (_ : Smooth (Y₀ y).prestable.projection)
      (J : Surface h (Y₀ x) ≃ₜ Surface h (Y₀ y)),
      (∀ z, J (loc h (Y₀ x) false z) =
        loc h (Y₀ y) false (z + finitePatches φ (t y) z)) ∧
      ∀ j, J (marked h j) = marked h j ∧
        ∀ᶠ u in 𝓝 (marked h j), ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ J u)
  have hv (y : V) : ∃ (r : Raw) (L : ℍ ≃ₜ ℍ), W y →
      (∃ (_ : Smooth (Y₀ y).prestable.projection)
        (J : Surface h (Y₀ x) ≃ₜ Surface h (Y₀ y)),
        UniformizedBy h (Y₀ y) r ∧ BasedPlane h (Y₀ y) (E.trans J) L ∧
        ∀ z, J (loc h (Y₀ x) false z) = loc h (Y₀ y) false (z + finitePatches φ (t y) z)) ∧
        Equivariant h L r ∧ LiftData G (finitePatches φ (t y)) 1
          (diskMove b.toSL2R (diskCenter F L b) F L) := by
    by_cases hy : W y
    · obtain ⟨hS, J, hJ, hj⟩ := hy
      obtain ⟨r, L, hu, hL, hB⟩ := based_endpoint h (Y₀ x) (Y₀ y) E he hE J hj
      exact ⟨r, L, fun _ => ⟨⟨hS, J, hu, hB, hJ⟩, hL,
        lifts_motion h (Pₙ) (Y₀ x) E F b.toSL2R (Y₀ y) J L he (finitePatches φ (t y)) 1
          (fun z => by rw [one_mul]; exact hJ z)
          (fun j => (hj j).1) hB.2 b b.toSL2R_smul_I⟩⟩
    exact ⟨r₀, F, fun h' => (hy h').elim⟩
  choose r L hL using hv
  refine ⟨E, r, F, L, b, r₀, φ, t, heq, ⟨he, hf⟩,
    sheet_regular h Pₙ (Y₀ x) E F b.toSL2R he hf, hs, hc, ?_, funext ht₀, ?_, hsep, ?_, ?_⟩
  · exact fun j => (ht j).comp ((c₀).analyticAt x)
  · rwa [hb']
  · intro c A hA j
    rw [hb', sheet, diskLift, diskOrbit_reference b.toSL2R F b heq hA j]
  filter_upwards [(c₀).continuous.continuousAt.eventually hm] with y hy using hL y hy

end Many
end Sphere
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
