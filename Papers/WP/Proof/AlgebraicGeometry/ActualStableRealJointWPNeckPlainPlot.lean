import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckPlainContinue
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckPlain
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckBoundedNode
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFibreSmoothPoint

/-! Lift a disk on the smooth unmarked part of the special fiber to nearby universal covers. -/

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

open Metric Brody WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicMargulis
local notation "Δ" s:max => linearGroup (BorderedWP.markedImage s)
local notation "marks" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable base)
local notation "O" => IsLocalRing.closedPoint ℂ
local notation "SL₂" => SL(2, ℝ)

attribute [local instance] finiteType PointedPrestableFamily.lfp PointedPrestableFamily.proper
local notation "κ₀" => StableMarkedFamilyOver.ground (Pieces.family (domains h) i)
local notation "p₀" => (pr) ≫ (κ₀)
local notation "dom" => LocalChart.domain (FramedChart.coordinates (domains h i))

variable {I : Type} (l : Ultrafilter I) (u : I → RealModel (WP.dimension g n))
    {x : RealModel (WP.dimension g n)}
    (hx : complexify (WP.dimension g n) x ∈ (domains h i).coordinates.domain)
    (hu : Tendsto u (l : Filter I) (𝓝 x))
local notation "L" => (l : Filter I)

variable (r : I → BorderedWP.MarkedRepresentation (actualWPPeripheral g n h) 0)
    [∀ j, Smooth ((domains h).curve i (complexify (WP.dimension g n) (u j))).prestable.projection]
    (he : ∀ j, UniformizedBy h ((domains h).curve i (complexify (WP.dimension g n) (u j))) (r j))


open ComplexEtale.Sheet
local notation "α₀" => pullback.fst (pr) (v₀ x)
local notation "R₁" y:max => StableMarkedCurveFamily.prestable (Y₀ y)

theorem plain_ground (p : Plain (Y₀ x)) :
    (p.val ≫ α₀) ≫ pr = v₀ x := by
  rw [Category.assoc,pullback.condition,← Category.assoc]
  exact (congrArg (fun j => j ≫ v₀ x) p.property.1).trans (Category.id_comp _)

theorem plain_regular (p : Plain (Y₀ x)) :
    (p.val ≫ α₀) O ∈ (pr).smoothLocus := by
  let Q := (Y₀ x).prestable.projection
  let t := Q.smoothLocus.ι
  let _ : Smooth (t ≫ Q) := smoothLocus_openRestriction_smooth _
  have hd := RationalGluing.smooth_open_dimension (Y₀ x) t
  exact (Forget.Submersion.fibre_smooth_iff (base) (v₀ x) (p.val O)).mp
    ⟨_,t,inferInstance,⟨p.val O,p.property.2.1⟩,rfl,hd⟩

theorem plain_away [IsClosedImmersion (v₀ x)] (p : Plain (Y₀ x)) (k : Fin n) :
    p.val ≫ α₀ ≠ v₀ x ≫ (marks) k := by
  intro h'
  apply p.property.2.2 k
  apply (cancel_mono (α₀)).mp
  exact h'.trans (pullback.lift_fst _ _ _).symm

include hx hu in
theorem plain_plot (a : ℂ → Plain (Y₀ x)) (w : ℂ)
    (ha : Plot (fun z => (a z).val) w) :
    ∃ d : ℝ, 0 < d ∧ ∃ b : I → ℂ → ℍ,
      (∀ᶠ j in L, ∀ t ∈ ball w d, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (b j) t) ∧
      ∀ t ∈ ball w d, Converges (fun j => plane h i (he j) (b j t)) L ((a t).val ≫ α₀) := by
  let _ := (domains h i).affine
  let _ := ((domains h).family i).noetherian
  let _ : IsClosedImmersion (v₀ x) := isClosedImmersion_of_comp_eq_id κ₀ _
    ((domains h i).coordinates.ground_eq hx)
  obtain ⟨d,hd,f,hf,hf'⟩ := continue_plot (base) (ha.post (α₀))
    (fun t => plain_ground h i (a t)) (plain_regular h i (a w)) (plain_away h i (a w))
    (near_base h i l u hx hu)
  let P (j : I) (b : ℂ → ℍ) :=
    ∀ t ∈ ball w d, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ b t ∧ plane h i (he j) (b t) = f j t
  have hb : ∀ᶠ j in L, ∃ b, P j b := by
    filter_upwards [near_ground h i l u hx hu,hf] with j hj hj'
    let _ : IsClosedImmersion (v₀(u j)) := isClosedImmersion_of_comp_eq_id κ₀ _ hj
    exact plain_patch_lift h i (he j) hd (f j) hj'.1 hj'.2
  let b (j : I) := Classical.epsilon (P j)
  have he' : ∀ᶠ j in L, P j (b j) := hb.mono fun _ hj => Classical.epsilon_spec hj
  refine ⟨d,hd,b,he'.mono fun _ hj t ht => (hj t ht).1,?_⟩
  intro t ht
  obtain ⟨W,hW,k,B,y,hB,hy,hB'⟩ := hf' t ht
  refine ⟨W,hW,k,B,y,hB,hy,?_⟩
  filter_upwards [hB',he'] with j hj hj' using hj.trans (hj' t ht).2.symm

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
