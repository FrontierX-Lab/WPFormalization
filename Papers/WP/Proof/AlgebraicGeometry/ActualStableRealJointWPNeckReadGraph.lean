import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckReadMove

/-! Alignment gives a well-defined correspondence of ordinary points. -/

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


variable (v : I → RealModel (WP.dimension g n)) {y : RealModel (WP.dimension g n)}
    (hy : complexify (WP.dimension g n) y ∈ (domains h i).coordinates.domain)
    (hv : Tendsto v (l : Filter I) (𝓝 y))
    (s : I → BorderedWP.MarkedRepresentation (actualWPPeripheral g n h) 0)
    [∀ j, Smooth ((domains h).curve i (complexify (WP.dimension g n) (v j))).prestable.projection]
    (hf : ∀ j, UniformizedBy h ((domains h).curve i (complexify (WP.dimension g n) (v j))) (s j))

def Corresponds (p : Plain (Y₀ x)) (q : Plain (Y₀ y)) : Prop :=
  ∃ (z : I → ℍ) (k : I → PSL2), Reads h i l u r he z p ∧
    Reads h i l v s hf (fun j => k j • z j) q ∧
    Carries h l r z s k ∧ Carries h l s (fun j => k j • z j) r (fun j => (k j)⁻¹)

theorem corresponds_flip {p : Plain (Y₀ x)} {q : Plain (Y₀ y)}
    (h₀ : Corresponds h i l u r he v s hf p q) :
    Corresponds h i l v s hf u r he q p := by
  obtain ⟨z,k,hz,hw,hk,hk'⟩ := h₀
  refine ⟨_,_,hw,?_,hk',?_⟩
  · simpa only [inv_smul_smul] using hz
  simpa only [inv_smul_smul,inv_inv] using hk

include hx hu hy hv in
theorem corresponds_reads (hn : 0 < n) {p : Plain (Y₀ x)} {q : Plain (Y₀ y)}
    (h₀ : Corresponds h i l u r he v s hf p q) (w : I → ℍ) (k' : I → PSL2)
    (hw : Reads h i l u r he w p) (hk' : Carries h l r w s k') :
    Reads h i l v s hf (fun j => k' j • w j) q := by
  obtain ⟨z,k,hz,hb,hk,_⟩ := h₀
  obtain ⟨a,ha⟩ := joint_lifts h i l u hx hu r he z w
    (plain_regular h i p) (plain_avoids h i p) hz hw
  let K (j : I) := (s j).val.hom (a j) * k j * ((r j).val.hom (a j))⁻¹
  have hK : Carries h l r w s K :=
    carries_center h l r _ _ s _ (carries_move h l r z s k hk a)
      ((ha.eventually (gt_mem_nhds one_pos)).mono fun _ h => h.le)
  let b (j : I) := (s j).val.hom (a j) • k j • z j
  have hb' : Reads h i l v s hf b q := by
    have heq : (fun j => plane h i (hf j) (b j)) =
        (fun j => plane h i (hf j) (k j • z j)) := funext fun _ => plane_word_move _ _ _ _ _
    unfold Reads
    rw [heq]
    exact hb
  apply nearby_node h i l v hy hv s hf b _ hb'
  apply ha.congr'
  filter_upwards [carries_unique h i l u hx hu r he hn w hw s K k' hK hk'] with j hj
  rw [← hj]
  have h₁ : b j = K j • (r j).val.hom (a j) • z j := by
    simp only [b,K,mul_smul,inv_smul_smul]
  rw [h₁,(isometry_smul ℍ (K j)).dist_eq]

include hx hu hy hv in
theorem corresponds_unique (hn : 0 < n) {p : Plain (Y₀ x)} {q q' : Plain (Y₀ y)}
    (h₀ : Corresponds h i l u r he v s hf p q)
    (h₁ : Corresponds h i l u r he v s hf p q') : q = q' := by
  obtain ⟨z,k,hz,hw,hk,_⟩ := h₁
  exact reads_unique h i l v s hf _
    (corresponds_reads h i l u hx hu r he v hy hv s hf hn h₀ z k hz hk) hw

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
