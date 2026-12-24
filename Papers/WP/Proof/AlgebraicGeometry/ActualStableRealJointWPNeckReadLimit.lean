import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckAlignedTurns
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckPlain
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCollapseCommute
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckPlainPlot
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFibreSmoothPoint

/-! Ordinary centres in a limiting family of punctured curves. -/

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


theorem plain_smooth_iff (C : Physical.Object g n) (p : C.prestable.curve) :
    p ∈ C.prestable.projection.smoothLocus ↔ SmoothAt C.prestable.projection p := by
  let f := C.prestable.projection
  constructor
  · intro hp
    have : Smooth (f.smoothLocus.ι ≫ f) := smoothLocus_openRestriction_smooth _
    exact ⟨_,f.smoothLocus.ι,inferInstance,⟨p,hp⟩,rfl,
      RationalGluing.smooth_open_dimension C _⟩
  rintro ⟨S,j,hj,z,rfl,hs⟩
  have : Smooth (j ≫ f) := SmoothOfRelativeDimension.smooth 1 _
  change z ∈ j ⁻¹ᵁ f.smoothLocus
  rw [Scheme.Hom.preimage_smoothLocus_eq,Scheme.Hom.smoothLocus_eq_top]
  trivial

def Reads (z : I → ℍ) (p : Plain (Y₀ x)) : Prop :=
  Converges (fun j => plane h i (he j) (z j)) L (p.val ≫ pullback.fst pr (v₀ x))

theorem plain_avoids (p : Plain (Y₀ x)) (t : Fin n) :
    p.val ≫ pullback.fst pr (v₀ x) ≠ v₀ x ≫ (σ₀) t := by
  intro ht
  apply p.property.2.2 t
  apply pullback.hom_ext
  · exact ht.trans (pullback.lift_fst _ _ _).symm
  exact p.property.1.trans (pullback.lift_snd _ _ _).symm

theorem reads_unique (z : I → ℍ) {p q : Plain (Y₀ x)}
    (hp : Reads h i l u r he z p) (hq : Reads h i l u r he z q) : p = q := by
  apply Subtype.ext
  apply pullback.hom_ext
  · exact Converges.unique pr hp hq
  exact p.property.1.trans q.property.1.symm

include hx hu in
theorem reads_of_loops (z : I → ℍ) {B : ℝ}
    (hb : ∀ᶠ j in L, ∃ a b : β, ¬ Commute a b ∧
      dist (z j) ((r j).val.hom a • z j) ≤ B ∧
      dist (z j) ((r j).val.hom b • z j) ≤ B) :
    ∃ p : Plain (Y₀ x), Reads h i l u r he z p := by
  obtain ⟨p,hp⟩ := plane_near h i l u hx hu r he z
  have hc := centre_limit h i l u r he hp
  have hm : ¬ (p o ∉ (pr).smoothLocus ∨ ∃ k, p = v₀ x ≫ (σ₀) k) := by
    intro hf
    obtain ⟨_,hj,a,b,hab,ha,hb'⟩ :=
      ((collapse_commute h i l u hx hu r he z hf hc B).and hb).exists
    exact hab (hj a b ha hb')
  have hv : p ≫ pr = v₀ x := by
    apply eval_injective
    apply RingHom.ext
    intro q
    exact tendsto_nhds_unique (((hc.post pr) q).congr' (Eventually.of_forall fun j =>
      congrArg (fun t => complexPointEval t q) (plane_base h i (he j) (z j))))
      (near_base h i l u hx hu q)
  let b := pullback.lift p (𝟙 k₀) (show p ≫ pr = (𝟙 k₀) ≫ v₀ x by rw [hv,Category.id_comp])
  have he' : b ≫ pullback.fst pr (v₀ x) = p := pullback.lift_fst _ _ _
  refine ⟨⟨b,pullback.lift_snd _ _ _,?_,?_⟩,?_⟩
  · apply (plain_smooth_iff (Y₀ x) _).mpr
    apply (Forget.Submersion.fibre_smooth_iff base (v₀ x) _).mpr
    change (b ≫ pullback.fst pr (v₀ x)) o ∈ _
    rw [he']
    exact not_not.mp ((not_or.mp hm).1)
  · intro k hk
    apply hm
    refine Or.inr ⟨k,?_⟩
    rw [← he',hk]
    exact pullback.lift_fst _ _ _
  unfold Reads
  dsimp only
  rw [he']
  exact hc

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
