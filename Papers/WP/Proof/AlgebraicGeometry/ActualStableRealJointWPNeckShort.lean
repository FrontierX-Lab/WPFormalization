import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckSheet
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRealizableOrdinary
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckNeighborhood

/-! In a varying uniformization every vanishing hyperbolic loop limits to a node. -/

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

attribute [local instance] PointedPrestableFamily.lfp PointedPrestableFamily.proper

theorem short_at_node {I : Type} (l : Ultrafilter I) (u : I → V₀) {x : V₀}
    (hx : c₀ x ∈ (domains h i).coordinates.domain) (hu : Tendsto u (l : Filter I) (𝓝 x))
    (r : I → Raw) [∀ j, Smooth (Y₀(u j)).prestable.projection]
    (he : ∀ j, UniformizedBy h (Y₀(u j)) (r j)) (z : I → ℍ)
    (c : ∀ j, linearGroup (BorderedWP.markedImage (r j)))
    (hc₀ : ∀ᶠ j in (l : Filter I), 2 < |Matrix.trace (c j).val.val|)
    (hd : Tendsto (fun j => dist (z j) ((c j).val • z j)) (l : Filter I) (𝓝 0))
    (p : Point X₀) (hc' : Brody.Converges (fun j => plane h i (he j) (z j)) l p) :
    p o ∉ (pr).smoothLocus := by
  intro hp
  obtain ⟨q,hc⟩ := plane_near h i l u hx hu r he z
  have hq : q = p := (centre_limit h i l u r he hc).unique pr hc'
  subst q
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
    Sheet.sparse_neighborhood (base) p hp
  rw [he'] at hs
  obtain ⟨b,hb,hb'⟩ := hc.lift j hm
  have ht := (Sheet.tendsto_around.mpr hb).eventually hV
  obtain ⟨δ,hδ,H⟩ := sparse_ball (l : Filter I) z _ (ht.and hb')
  have hS₀ := (Sheet.tendsto_around.mpr hv).eventually hs
  have hU₀ := hu'.eventually ((domains h i).coordinates.isOpen.mem_nhds hx)
  obtain ⟨t,hT,hS,hE,hU,hD⟩ := (H.and (hS₀.and (hc₀.and (hU₀.and
    (hd.eventually (gt_mem_nhds hδ)))))).exists
  obtain ⟨d,a,hd',hf,hi,ho',ha⟩ := hS
  let _ : IsClosedImmersion (v₀ (u t)) :=
    isClosedImmersion_of_comp_eq_id ((domains h).family i).ground _
      ((domains h i).coordinates.ground_eq hU)
  refine hyperbolic_sparse h i (he t) hd' a hf hi p x ho' (c t) hE (δ := δ) (z := z t) ?_ ?_
  · rw [mem_ball,dist_comm]; exact hD
  · intro v hv'
    obtain ⟨h₀,h₁⟩ := hT v hv'
    change b (t,v) ≫ j = plane h i (he t) v at h₁
    rw [← h₁]
    apply ha _ h₀
    rw [← Category.assoc,h₁,plane_base]

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
