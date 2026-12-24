import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBrodyCauchy

/-! Read the hyperbolic metric using a local lift of the original frame. -/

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
open MarkDisk Brody

variable {B : Scheme.{0}} (F : StableMarkedCurveFamily B g (n + 1))
    (r : unit B ≅ markedCotangent F 0)
local notation "σ" => F.prestable.marks 0
local notation "ε" => actualMarkedOpenEvaluation
local notation "π₀" => F.prestable.projection

open Clutch.Contract
variable {I : Type} {L : Filter I} [IsAffine B] [IsLocallyNoetherian B]
    (q : B ⟶ K₀) [LocallyOfFiniteType q] {u : I → Point B} {p : Point B}
local notation "o" => IsLocalRing.closedPoint ℂ

theorem frame_bound (U : UniformizesCurves hr) (hk : Keeps F.prestable (p (o)))
    (hg : p ≫ q = 𝟙 _) (hu : PointLimit u L p) (hq : ∀ᶠ i in L, u i ≫ q = 𝟙 _) :
    ∃ K : ℝ, ∀ᶠ i in L, ∀ [Smooth (cartesianStableFamily F (u i)).prestable.projection],
      cotangentWeight hr U (F := cartesianStableFamily F (u i)) (fibreFrame (u i) r) ≤ K := by
  classical
  let S := {i | Smooth (cartesianStableFamily F (u i)).prestable.projection}
  let L₀ := L ⊓ 𝓟 S
  let D (i : I) : ℂ → Point F.prestable.curve :=
    if h : Smooth (cartesianStableFamily F (u i)).prestable.projection then
      let _ := h
      centralDisk hr F (u i)
    else fun _ => u i ≫ (σ)
  have hc : ∀ᶠ i in L₀, u i ≫ q = 𝟙 _ ∧ CoverDisk F (u i) (D i) := by
    refine eventually_inf_principal.mpr (hq.mono fun i hi hs => ⟨hi,?_⟩)
    have h : Smooth (cartesianStableFamily F (u i)).prestable.projection := hs
    rw [show D i = centralDisk hr F (u i) from dite_eq_left h]
    exact central_cover hr F (u i)
  have hu' : PointLimit u L₀ p := fun s => (hu s).mono_left inf_le_left
  have ht := cover_normal F q hr hk hg hu' hc
  obtain ⟨W,hW,hx,_⟩ := exists_isAffineOpen_mem_and_subset
    (x := (p ≫ (σ)) (o)) (U := ⊤) trivial
  obtain ⟨v,hv⟩ := one_coefficient F r hW
  obtain ⟨K,hK⟩ := disk_cauchy ht
    (hc.mono fun _ hi z hz => (hi.2.2.2 z hz).1) hx ((inclusion (σ)).app W v)
  refine ⟨K,?_⟩
  filter_upwards [eventually_inf_principal.mp hK] with i hi h
  obtain ⟨a,ha,ha'⟩ := hi h
  have he : D i = centralDisk hr F (u i) := dite_eq_left h
  rw [he] at ha'
  rwa [read_weight hr F r (u i) U v hv ha']

end Surface.Variation
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
