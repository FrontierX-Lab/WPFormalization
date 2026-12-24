import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPGenusExcision
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCurvatureInterior
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPGenusScalar
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspSubGreen
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPGenusIdentity
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPGenusOverlap
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPStokesFour
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSemipositiveCurrent

/-! Simultaneous excision and cancellation for the full stable curve form. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
open Forget Forget.Descent Pieces Pieces.Moving
open Collision (stable_succ dimension_succ)
open Collision.FibrePatch Forget.Fibre.System
open Physical Physical.SmoothCurves Physical.Holonomy.Goldman.Periods
namespace Drop.Genus

attribute [local instance] finiteType
local notation "hr₁" => stable_succ hr
local notation "V" => RealModel (WP.dimension g n)
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n
local notation "c₀" => complexify d₀
local notation "R₀" => comparisons hr
local notation "D₀" => dimension_succ hr

open scoped Real

section
open Physical.Boundary
local notation "d₁" => WP.dimension g (n + 1)
local notation "R₁" => comparisons hr₁
local notation "J₁" => Index (families hr₁)

open Moving.FibreIntegral Moving.FibreIntegral.Relative.Density
open Forget.Fibre Physical.Liouville Surface Relative Origin
open Extension

variable {hr}
local notation "h₄" => hr
local notation "h₅" => stable_succ hr
local notation "d₄" => WP.dimension g n
local notation "c₄" => complexify (WP.dimension g n)
local notation "J₄" => Hermitian.J (WP.dimension g n)
local notation "V₄" => RealModel (WP.dimension g n)
local notation "ν₄" => markedMetric h₄

variable (μ : SourceMetric hr) {W : NormalWindows (frames hr)}
    (hW : AdaptedWindows W) {i : Index (families hr)}
    {p : RealModel (WP.dimension g n)} (hp : p ∈ smoothOpen hr i)

local notation "Fₙ" => interiorValue μ ν₄ hW
local notation "Y₄" => Pieces.curve (domains h₄) i (c₄ p)
local notation "U" a:max => familyCover a (comparisons h₄) (And.left hp)
  (dimension_succ h₄) (atlas h₄) (atlas h₅)
local notation "j₄" => SmoothCurves.rotation d₄

theorem marked_split :
    letI := hp.2
    ∃ S : Forget.Fibre.System (forget h₄) (Y₄), ∀ a b : V₄,
      hessian j₄ (Fₙ i) a b p =
        2 * π ^ 2 * ∑ k, ∫ z, nativeSquare hp.1 S k (c₄ a) (c₄ b) z := by
  let _ := hp.2
  obtain ⟨S,A,hA,he⟩ := interior_curvature μ ν₄ hW hp (uniformizes h₄)
    (fun _ _ _ => rfl)
  refine ⟨S,fun a b => ?_⟩
  obtain ⟨hi,hr⟩ := he a b
  have hc :
      (∑ k, hessian J₄ (push (weightedKernel μ ν₄ hp S k)) (c₄ a) (c₄ b) (c₄ p)) =
      (∑ k, ∫ z, nativeSquare hp.1 S k (c₄ a) (c₄ b) z) -
        ∑ k, ∫ z, (U S).square A (c₄ a) (c₄ b) k z :=
    excision_exact hp.1 S μ A (c₄ a) (c₄ b) hA hi
  rw [hr,hc]
  ring

end

/- Every rotational diagonal of the intrinsic trace is nonnegative. -/
section
open WP.Geometry.Prestable Physical.Boundary Surface Forget.Fibre
open Physical.Liouville Moving.FibreIntegral Metric
variable {hr}
local notation "h₄" => hr
local notation "h₅" => stable_succ hr
local notation "U₄" => uniformizes h₄
local notation "d₄" => WP.dimension g n
local notation "d₅" => WP.dimension g (n + 1)
local notation "Q₅" => domains h₅
local notation "B" => Model d₄ × ℂ
local notation "R₄" => comparisons h₄
local notation "D₄" => dimension_succ h₄
variable {i : Index (families hr)}
    {x y : Model (WP.dimension g n)}
local notation "Y" => Pieces.curve (domains h₄) i x
local notation "Y'" => Pieces.curve (domains h₄) i y
local notation "coords" => FramedChart.coordinates (domains h₄ i)
local notation "base" => StableMarkedFamilyOver.family (Pieces.family (domains h₄) i)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base)
local notation "oldMark" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable base)
variable (hx : x ∈ (domains hr i).coordinates.domain)
    [Smooth ((domains hr).curve i x).prestable.projection]
    (S : Forget.Fibre.System (forget hr) ((domains hr).curve i x))
    (k : Fin S.size) {z : ℂ}
local notation "D" => System.patch S k
local notation "L" => Patch.sheet (D) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "H" => Patch.familyPoint (D) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "G" p:max => Pieces.curve (domains h₅) (Patch.i (D)) ((L) p)

local notation "K" => prodJ (Hermitian.J d₄)


local notation "J₄" => Hermitian.J d₄
local notation "A₄" => ver (Model d₄) 1
local notation "B₄" => ver (Model d₄) Complex.I
local notation "Z₄" => (A₄, B₄)
local notation "φ₄" => leafLog (markedMetric h₄) hx S k
local notation "w₄" => leafWeight (markedMetric h₄) hx S k


variable (l : Fin S.size)
local notation "χ₄" => S.familyCover R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "T₄" => Relative.Cover.change (χ₄) k l
local notation "F₄" => Relative.Change.F (T₄)
local notation "L₁" => Patch.sheet (S.patch l) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "H₁" => Patch.familyPoint (S.patch l) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "w₁" => leafWeight (markedMetric h₄) hx S l
local notation "φ₁" => leafLog (markedMetric h₄) hx S l

variable (u v : Model (WP.dimension g n))

theorem trace_nonnegative : 0 ≤ nativeTrace hx S u (J₄ u) := by
  apply Finset.sum_nonneg
  intro j _
  apply integral_nonneg_of_ae
  filter_upwards [Physical.Liouville.Puncture.no_origin] with w hn
  by_cases h : S.weight j j w = 0
  · simp [h]
  have hz := S.weight_inner j (subset_tsupport _ h)
  have hd := ball_subset_closedBall (ball_subset_ball (S.disk j).small_lt.le hz)
  have ho := fun t (ht : (S.disk j).point w = (Y).prestable.marks t) =>
    hn ((S.patch j).isolated w hd t ht)
  have hw : 0 ≤ S.weight j j w := by
    rw [System.weight, System.total]
    exact mul_nonneg (S.disk j).pad.nonneg (div_nonneg
      ((S.disk j).cutoff_nonneg _) (Finset.sum_nonneg fun a _ => (S.disk a).cutoff_nonneg _))
  apply mul_nonneg hw
  rw [fibre_diagonal hx S j hz ho]
  exact mul_nonneg (by positivity) (Complex.normSq_nonneg _)

end

/- The actual semipositive representative of the logarithmic class on every stable curve. -/
section
open Physical.Boundary
local notation "d₁" => WP.dimension g (n + 1)
local notation "R₁" => comparisons hr₁
local notation "J₁" => Index (families hr₁)

open Moving.FibreIntegral Moving.FibreIntegral.Relative.Density
open Forget.Fibre Physical.Liouville Surface Relative Origin
open Extension

variable {hr}
local notation "h₄" => hr
local notation "h₅" => stable_succ hr
local notation "d₄" => WP.dimension g n
local notation "c₄" => complexify (WP.dimension g n)
local notation "J₄" => Hermitian.J (WP.dimension g n)
local notation "V₄" => RealModel (WP.dimension g n)
local notation "ν₄" => markedMetric h₄

variable (μ : SourceMetric hr) {W : NormalWindows (frames hr)}
    (hW : AdaptedWindows W) {i : Index (families hr)}
    {p : RealModel (WP.dimension g n)} (hp : p ∈ smoothOpen hr i)

local notation "Fₙ" => interiorValue μ ν₄ hW
local notation "Y₄" => Pieces.curve (domains h₄) i (c₄ p)
local notation "U" a:max => familyCover a (comparisons h₄) (And.left hp)
  (dimension_succ h₄) (atlas h₄) (atlas h₅)
local notation "j₄" => SmoothCurves.rotation d₄

theorem marked_levi_trace :
    letI := hp.2
    ∃ S : Forget.Fibre.System (forget h₄) (Y₄), ∀ a b : V₄,
      hessian j₄ (Fₙ i) a b p = nativeTrace hp.1 S (c₄ a) (c₄ b) := by
  let _ := hp.2
  obtain ⟨S,h⟩ := marked_split μ hW hp
  exact ⟨S,fun a b => (h a b).trans (fibre_fibre_trace hp.1 S (c₄ a) (c₄ b))⟩

include hp in
theorem marked_positive (hf : FlatAtSites h₄ (forget h₄).nodeLocus μ) :
    Semipositive (markedScalar μ hW hf) i p := by
  let _ := hp.2
  obtain ⟨S,h⟩ := marked_levi_trace μ hW hp
  intro a
  change 0 ≤ hessian j₄ (Fₙ i) a (j₄ a) p
  rw [h, complex_rotation]
  exact trace_nonnegative hp.1 S (c₄ a)

end
end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
