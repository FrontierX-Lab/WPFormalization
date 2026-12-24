import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckJointNeighborhood
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckReadSchwarz

/-! Two lifts of a single limiting point approach one another up to the deck group. -/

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


open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis Developing Brody
open Physical.Surgery
local notation "β" => Deck (Subtype.val R₀)

variable {I : Type} (l : Ultrafilter I) (u : I → RealModel (WP.dimension g n))
    {x : RealModel (WP.dimension g n)}
    (hx : complexify (WP.dimension g n) x ∈ (domains h i).coordinates.domain)
    (hu : Tendsto u (l : Filter I) (𝓝 x))
local notation "L" => (l : Filter I)
variable (r : I → BorderedWP.MarkedRepresentation (actualWPPeripheral g n h) 0)
    [∀ j, Smooth ((domains h).curve i (complexify (WP.dimension g n) (u j))).prestable.projection]
    (he : ∀ j, UniformizedBy h ((domains h).curve i (complexify (WP.dimension g n) (u j))) (r j))


open IsManifold

theorem plane_word {y : V₀} {s : Raw} [Smooth (Y₀ y).prestable.projection]
    (e : UniformizedBy h (Y₀ y) s) {z w : ℍ} (hw : plane h i e z = plane h i e w) :
    ∃ a : β, s.val.hom a • z = w := by
  apply oldChart_word e
  apply Surface.ext
  apply pullback.hom_ext
  · exact hw
  exact (oldChart h e z).ground.trans (oldChart h e w).ground.symm

theorem plane_word_move {y : V₀} {s : Raw} [Smooth (Y₀ y).prestable.projection]
    (e : UniformizedBy h (Y₀ y) s) (z : ℍ) (a : β) :
    plane h i e (s.val.hom a • z) = plane h i e z :=
  congrArg (fun c : Surface h (Y₀ y) => c.point ≫ pullback.fst pr (v₀ y))
    (oldChart_deck h e a z)

include hx hu in
theorem joint_lifts (z w : I → ℍ) {p : Point X₀}
    (hp : p o ∈ (pr).smoothLocus) (ho : ∀ t, p ≠ v₀ x ≫ (σ₀) t)
    (hz : Converges (fun j => plane h i (he j) (z j)) L p)
    (hw : Converges (fun j => plane h i (he j) (w j)) L p) :
    ∃ a : I → β, Tendsto (fun j => dist ((r j).val.hom (a j) • z j) (w j)) L (𝓝 0) := by
  let _ := (domains h i).affine
  let _ := ((domains h).family i).noetherian
  have hu' := (c₀).continuous.continuousAt.tendsto.comp hu
  have hv := near_base h i l u hx hu
  have he' : p ≫ pr = v₀ x := by
    apply eval_injective
    apply RingHom.ext
    intro q
    exact tendsto_nhds_unique (((hz.post pr) q).congr' (Eventually.of_forall fun j =>
      congrArg (fun t => complexPointEval t q) (plane_base h i (he j) (z j)))) (hv q)
  have hclosed : IsClosedImmersion (p ≫ pr) := by
    rw [he']
    exact isClosedImmersion_of_comp_eq_id ((domains h).family i).ground _
      ((domains h i).coordinates.ground_eq hx)
  obtain ⟨A,f,hf,m,hm,t,d,ht,hd,V,hV,hs⟩ :=
    Sheet.ordinary_joint_neighborhood base p hp (by rw [he']; exact ho)
  rw [he'] at hs
  obtain ⟨b,hb,hb'⟩ := hz.lift f hm
  obtain ⟨c,hc,hc'⟩ := hw.lift f hm
  have h₁ := Sheet.tendsto_around.mpr hb
  have h₂ := Sheet.tendsto_around.mpr hc
  have h₃ := ht.comp h₁
  have h₄ := ht.comp h₂
  let P (j : I) (G : ℂ → ℍ) :=
    (∀ v ∈ ball (0 : ℂ) d, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ G v) ∧
    plane h i (he j) (G (t (b j))) = plane h i (he j) (z j) ∧
    plane h i (he j) (G (t (c j))) = plane h i (he j) (w j)
  let G (j : I) := Classical.epsilon (P j)
  have hG : ∀ᶠ j in L, P j (G j) := by
    filter_upwards [h₁.eventually hV,h₂.eventually hV,hb',hc',
      (Sheet.tendsto_around.mpr hv).eventually hs,
      hu'.eventually ((domains h i).coordinates.isOpen.mem_nhds hx),
      h₃.eventually (ball_mem_nhds _ hd),h₄.eventually (ball_mem_nhds _ hd)]
        with j hB hC hB' hC' hS hU h₅ h₆
    apply Classical.epsilon_spec
    let _ : IsClosedImmersion (v₀ (u j)) :=
      isClosedImmersion_of_comp_eq_id ((domains h).family i).ground _
        ((domains h i).coordinates.ground_eq hU)
    obtain ⟨a,ha,ha',ht'⟩ := hS
    obtain ⟨F,hF⟩ := plain_disk_lift h i (he j) hd a ha ha'
    refine ⟨F,fun v h => (hF v h).1,?_,?_⟩
    · exact (hF _ h₅).2.trans ((ht' _ hB (by rw [← Category.assoc,hB',plane_base])).trans hB')
    exact (hF _ h₆).2.trans ((ht' _ hC (by rw [← Category.assoc,hC',plane_base])).trans hC')
  let q (j : I) (a : β) := dist ((r j).val.hom a • z j) (w j) =
    dist (G j (t (b j))) (G j (t (c j)))
  refine ⟨fun j => Classical.epsilon (q j),?_⟩
  apply (joint_distance l hd 0 _ _ h₃ h₄ G (hG.mono (fun _ hj => hj.1))).congr'
  filter_upwards [hG] with j hj
  symm
  apply Classical.epsilon_spec (p := q j)
  obtain ⟨a,ha⟩ := plane_word h i (he j) hj.2.1.symm
  obtain ⟨a',ha'⟩ := plane_word h i (he j) hj.2.2
  refine ⟨a'*a,?_⟩
  unfold q
  rw [map_mul,mul_smul,ha,← ha',(isometry_smul ℍ ((r j).val.hom a')).dist_eq]

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
