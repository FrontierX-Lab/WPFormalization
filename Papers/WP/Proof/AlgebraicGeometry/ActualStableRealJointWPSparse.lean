import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSparseSheet
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRealizableImages

/-! Near a smooth unmarked Brody limit, a short displacement cannot change the lift. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource


namespace Surface

open WP.V5.Local.BorderedWP
open Physical.Holonomy.Goldman.Periods
open scoped UpperHalfPlane Manifold MatrixGroups
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel
open Physical.Holonomy.Goldman.Periods.Filling
open WP.Geometry.Prestable Pieces
namespace Realizable

variable {g n : ℕ} (h : 2 < 2 * g + n)
local notation "P₀" => actualWPPeripheral g n h
local notation "R₀" => actualWPReference g n h
local notation "V₀" => RealModel (WP.dimension g n)
local notation "Raw" => BorderedWP.MarkedRepresentation (P₀) 0
local notation "Class" => BorderedWP.MarkedClass (P₀) 0


variable (i : Index (families h))
local notation "c₀" => complexify (WP.dimension g n)
local notation "Y₀" y:max => Pieces.curve (domains h) i (c₀ y)
local notation "base" => StableMarkedFamilyOver.family (Pieces.family (domains h) i)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base)
local notation "X₀" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable base)
local notation "v₀" y:max => LocalChart.point (FramedChart.coordinates (domains h i)) (c₀ y)
local notation "k₀" => Spec (CommRingCat.of ℂ)

open Metric
local notation "σ₀" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable base)
local notation "o" => IsLocalRing.closedPoint ℂ

theorem sparse_ball {I : Type} (l : Filter I) (z : I → ℍ) (P : I × ℍ → Prop)
    (hp : ∀ᶠ t in l.comap (Prod.fst : I × ℍ → I) ⊓
      (𝓝 (0 : ℝ)).comap (fun t : I × ℍ => dist (z t.1) t.2), P t) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in l, ∀ w ∈ ball (z j) δ, P (j,w) := by
  obtain ⟨U,hU,V,hV,h⟩ := mem_inf_iff_superset.mp hp
  obtain ⟨A,hA,ha⟩ := mem_comap.mp hU
  obtain ⟨B,hB,hb⟩ := mem_comap.mp hV
  obtain ⟨δ,hδ,hs⟩ := Metric.mem_nhds_iff.mp hB
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hA] with j hj w hw
  apply h (a := (j,w))
  refine ⟨ha hj,hb (hs ?_)⟩
  simpa only [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg,dist_comm] using hw

attribute [local instance] PointedPrestableFamily.lfp

theorem sparse {I : Type} (l : Ultrafilter I) (u : I → V₀) {x : V₀}
    (hx : c₀ x ∈ (domains h i).coordinates.domain) (hu : Tendsto u (l : Filter I) (𝓝 x))
    (r : I → Raw) [∀ j, Smooth (Y₀(u j)).prestable.projection]
    (he : ∀ j, UniformizedBy h (Y₀(u j)) (r j)) (z w : I → ℍ)
    (hd : Tendsto (fun j => dist (z j) (w j)) (l : Filter I) (𝓝 0))
    (hw : ∀ᶠ j in (l : Filter I), plane h i (he j) (z j) = plane h i (he j) (w j))
    (p : Point X₀) (hp : p o ∈ (pr).smoothLocus) (ho : ∀ m, p ≠ v₀ x ≫ (σ₀) m)
    (hc : Brody.Converges (fun t : I × ℍ => plane h i (he t.1) t.2)
      ((l : Filter I).comap Prod.fst ⊓
        (𝓝 (0 : ℝ)).comap (fun t : I × ℍ => dist (z t.1) t.2)) p) :
    ∀ᶠ j in (l : Filter I), z j = w j := by
  let _ := (domains h i).affine
  let _ := ((domains h).family i).noetherian
  have hu' := (c₀).continuous.continuousAt.tendsto.comp hu
  have hv : PointLimit (fun j => v₀ (u j)) (l : Filter I) (v₀ x) :=
    fun q =>
      (((domains h i).coordinates.analytic _ hx).self_of_nhds q).continuousAt.tendsto.comp hu'
  have hl : Tendsto (fun j => (j,z j)) (l : Filter I)
      ((l : Filter I).comap Prod.fst ⊓
        (𝓝 (0 : ℝ)).comap (fun t : I × ℍ => dist (z t.1) t.2)) := by
    rw [tendsto_inf,tendsto_comap_iff,tendsto_comap_iff]
    exact ⟨tendsto_id,by simpa only [Function.comp_def,dist_self] using
      (tendsto_const_nhds (x := (0 : ℝ)) (f := (l : Filter I)))⟩
  have he' : p ≫ pr = v₀ x := by
    have hb := (hc.along hl).post (pr)
    apply eval_injective
    apply RingHom.ext
    intro q
    exact tendsto_nhds_unique ((hb q).congr' (Eventually.of_forall fun j =>
      congrArg (fun t => complexPointEval t q) (plane_base h i (he j) (z j)))) (hv q)
  have hclosed : IsClosedImmersion (p ≫ pr) := by
    rw [he']
    exact isClosedImmersion_of_comp_eq_id ((domains h).family i).ground _
      ((domains h i).coordinates.ground_eq hx)
  obtain ⟨A,j,hj,m,hm,V,hV,hs⟩ :=
    Sheet.ordinary_neighborhood (base) p hp (by rw [he']; exact ho)
  rw [he'] at hs
  obtain ⟨b,hb,hb'⟩ := hc.lift j hm
  have ht := (Sheet.tendsto_around.mpr hb).eventually hV
  obtain ⟨δ,hδ,H⟩ := sparse_ball (l : Filter I) z _ (ht.and hb')
  filter_upwards [H,(Sheet.tendsto_around.mpr hv).eventually hs,hw,
    hu'.eventually ((domains h i).coordinates.isOpen.mem_nhds hx),
    hd.eventually (gt_mem_nhds hδ)] with t hT hS hE hU hD
  obtain ⟨d,a,hd',hf,hi,ho',ha⟩ := hS
  let _ : IsClosedImmersion (v₀ (u t)) :=
    isClosedImmersion_of_comp_eq_id ((domains h).family i).ground _
      ((domains h i).coordinates.ground_eq hU)
  apply plane_sparse h i (he t) hd' a hf hi ho' (δ := δ) _ hE
  · intro v hv'
    obtain ⟨h₀,h₁⟩ := hT v hv'
    change b (t,v) ≫ j = plane h i (he t) v at h₁
    rw [← h₁]
    apply ha _ h₀
    rw [← Category.assoc,h₁,plane_base]
  rw [mem_ball,dist_comm]
  exact hD

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
