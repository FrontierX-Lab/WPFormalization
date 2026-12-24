import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfacePathSection
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfacePathReadTotal

/-! Recover the actual conormal scalar of an algebraic family of vertical coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric Set IsManifold
open scoped Manifold ContDiff Topology UpperHalfPlane MatrixGroups
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Surface.Variation

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open Physical.Holonomy.Goldman.Periods Physical.Holonomy.Goldman.Periods.Filling
open Physical.Holonomy.Goldman.Periods.Filling.Developing
open WP.Analysis.PlanarRegularity WP.Analysis.PlanarRegularity.Beltrami
open WP.V5.GenuineChildCut WP.V5.Local.BorderedWP WP.V5.Local.WPSource
open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.ConformalWitness.FilledComplex WP.V5.Local.ConformalWitness.CuspDiskFamily
open Collision (stable_succ dimension_succ)

local notation "K₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)
local notation "h₊" => stable_succ hr
local notation "𝔻₀" => ball (0 : ℂ) 1
local notation "P₁" => actualWPPeripheral g n hr
local notation "SL₂" => SL(2, ℝ)

open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open Deligne Deligne.Sections
open WP.Geometry.IntrinsicConormalMatching.Coherence
open Deligne.Retained Deligne.Retained.Valuation
open MarkDisk
local notation "ε" => actualMarkedOpenEvaluation
variable {B : Scheme.{0}} (F : StableMarkedCurveFamily B g (n + 1))
    (r : unit B ≅ markedCotangent F 0) {W : F.prestable.curve.Opens}
    (v : Γ(ideal (F.prestable.marks 0), W)) (p : Point B)

local notation "σ" => F.prestable.marks 0
local notation "G" => cartesianStableFamily F p
local notation "τ" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable (G)) 0
local notation "f" => pullback.fst F.prestable.projection p
local notation "l₀" => fibreFrame p r


open Physical.Holonomy.Goldman.Periods WP.V5.Local.BorderedWP
variable [Smooth (cartesianStableFamily F p).prestable.projection] [IsClosedImmersion p]
    {M : Scheme.{0}} [IsAffine M] (u : M ⟶ F.prestable.curve)
    {a : ℂ → Point M}



include hr in
theorem disk_arc (hp : ⊤ ≤ p ⁻¹ᵁ ((σ) ⁻¹ᵁ W)) (ha : AnalyticPoints a 0)
    (h₀ : a 0 ≫ u = p ≫ (σ))
    (h : ∀ᶠ z in 𝓝 0, (a z ≫ u) ≫ F.prestable.projection = p ∧
      ∃ h : ⊤ ≤ (a z ≫ u) ⁻¹ᵁ W, ε (a z ≫ u) W h ((inclusion (σ)).app W v) = z) :
    ∃ (A : AtMark (G)) (b : Retained.Chart (G) 0) (t : ℂ → ℂ),
      t 0 = 0 ∧ AnalyticAt ℂ t 0 ∧
      ε p ((σ) ⁻¹ᵁ W) hp (coefficient F r v) * A.frameValue b (l₀) * deriv t 0 = 1 ∧
      ∀ᶠ z in 𝓝 0, A.D.point (t z) ≫ f = a z ≫ u := by
  let A := atMarkDisc hr (G)
  have hy : a 0 ≫ u = A.D.point 0 ≫ f := by
    rw [A.center, h₀]
    exact (cartesianMarks_fst F.prestable.projection p F.prestable.marks
      F.prestable.section_eq 0).symm
  obtain ⟨t,ht,hz,he⟩ := arc u (f) A.D ha (h.mono fun z hz' => by
    let b := pullback.lift (a z ≫ u) (𝟙 K₀) (hz'.1.trans (Category.id_comp p).symm)
    exact ⟨b, (pullback.lift_fst _ _ _).symm,pullback.lift_snd _ _ _⟩) hy
  have hW : (τ) ⁻¹ᵁ (f ⁻¹ᵁ W) = ⊤ := by
    rw [← Scheme.Hom.comp_preimage,show (τ) ≫ f = p ≫ (σ) from
      cartesianMarks_fst F.prestable.projection p F.prestable.marks F.prestable.section_eq 0]
    exact top_unique hp
  obtain ⟨c,hc⟩ := Retained.Chart.inside (G) 0 ((f) ⁻¹ᵁ W) hW
  refine ⟨A,c,t,hz,ht,unit_derivative F r v p hp A c hc ht hz ?_,he.mono fun _ h => h.2.symm⟩
  filter_upwards [he,h] with z he' hz'
  suffices ∃ h : ⊤ ≤ (A.D.point (t z) ≫ f) ⁻¹ᵁ W,
      ε (A.D.point (t z) ≫ f) W h ((inclusion (σ)).app W v) = z from this
  rw [← he'.2]
  exact hz'.2

end Surface.Variation
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
