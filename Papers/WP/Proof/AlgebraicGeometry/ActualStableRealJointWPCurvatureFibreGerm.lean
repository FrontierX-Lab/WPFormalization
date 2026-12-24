import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCurvatureFibreCorrect

/-! Compare the two vertical curvatures in the original kernel on a regular germ. -/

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
namespace Drop.Several

attribute [local instance] finiteType
local notation "hr₁" => stable_succ hr
local notation "V" => RealModel (WP.dimension g n)
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n
local notation "c₀" => complexify d₀
local notation "R₀" => comparisons hr
local notation "D₀" => dimension_succ hr

open scoped Real

open WP.Geometry.Prestable Physical.Boundary Surface Surface.Sphere Forget.Fibre
open Physical.Liouville Moving.FibreIntegral Metric Surface.Sphere.Universal
variable {qₙ : ℕ}
local notation "h₄" => stable_count qₙ
local notation "h₅" => stable_count (qₙ + 1)
local notation "U₄" => genusZero_uniformizes h₄
local notation "d₄" => WP.dimension 0 (qₙ + 3)
local notation "d₅" => WP.dimension 0 (qₙ + 4)
local notation "Q₅" => domains h₅
local notation "B" => Model d₄ × ℂ
local notation "R₄" => comparisons h₄
local notation "D₄" => dimension_succ h₄
variable {i : Index (families (stable_count qₙ))}
    {x y : Model (WP.dimension 0 (qₙ + 3))}
local notation "Y" => Pieces.curve (domains h₄) i x
local notation "Y'" => Pieces.curve (domains h₄) i y
local notation "coords" => FramedChart.coordinates (domains h₄ i)
local notation "base" => StableMarkedFamilyOver.family (Pieces.family (domains h₄) i)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base)
local notation "oldMark" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable base)
variable (hx : x ∈ (domains (stable_count qₙ) i).coordinates.domain)
    [Smooth ((domains (stable_count qₙ)).curve i x).prestable.projection]
    (S : Forget.Fibre.System (forget (stable_count qₙ)) ((domains (stable_count qₙ)).curve i x))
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
local notation "φ₄" => leafLog (markedSphereMetric h₄) hx S k
local notation "w₄" => leafWeight (markedSphereMetric h₄) hx S k


variable (l : Fin S.size)
local notation "χ₄" => S.familyCover R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "T₄" => Relative.Cover.change (χ₄) k l
local notation "F₄" => Relative.Change.F (T₄)
local notation "L₁" => Patch.sheet (S.patch l) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "H₁" => Patch.familyPoint (S.patch l) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "w₁" => leafWeight (markedSphereMetric h₄) hx S l
local notation "φ₁" => leafLog (markedSphereMetric h₄) hx S l

variable (m : SourceMetric (stable_count qₙ))
local notation "m₄" => logMetric m (Patch.i (D)) ∘ (L)
local notation "F₀" a:max => frameDiff hx S a m

open Relative

variable (A : Relative.Curvature (S.familyCover
      (comparisons (stable_count qₙ)) hx (dimension_succ (stable_count qₙ))
      (atlas (stable_count qₙ)) (atlas (stable_count (qₙ + 1)))))
    (f : Relative.Field (S.familyCover
      (comparisons (stable_count qₙ)) hx (dimension_succ (stable_count qₙ))
      (atlas (stable_count qₙ)) (atlas (stable_count (qₙ + 1)))))

local notation "dK" => sliceKernel m (markedSphereMetric h₄) (Patch.i (D)) (L)
local notation "wgt" => Relative.Cover.weight (χ₄) k k


theorem reference_near (hA : S.Framed R₄ hx D₄ (atlas h₄) (atlas h₅) m A)
    (hz : z ∈ closedBall (0 : ℂ) (S.disk k).r) :
    ∀ᶠ p in 𝓝 (x, z), ContDiffAt ℝ ∞ (m₄) p ∧
      (∀ b c, coefficients (A.form k) b c p = hessian K (m₄) b c p) ∧
        readMetric m (D).i (L) p A₄ B₄ = hessian K (m₄) A₄ B₄ p := by
  obtain ⟨g, hg, ht, he⟩ := hA
  obtain ⟨hl, ha⟩ := (D).sheet_near R₄ hx D₄ (atlas h₄) (atlas h₅) hz
  filter_upwards [hl.eventually_analyticAt, ha, (ht k z hz).eventuallyEq_nhds] with p h h' hq
  have hs := (log_smooth m h'.1).comp p (h.contDiffAt.restrict_scalars ℝ)
  refine ⟨hs, ?_, (read_as_hessian m h h'.1 hs EventuallyEq.rfl _ _).symm⟩
  rw [he]
  exact Relative.congr K hq

theorem frame_near (hz : z ∈ ball (0 : ℂ) (S.disk k).small.r)
    (ho : ∀ t, (S.disk k).point z ≠ (Y).prestable.marks t) :
    ∀ᶠ p in 𝓝 (x, z), ContDiffAt ℝ ∞ w₄ p ∧
      dK p = (F₀ k) p * (readMetric m (D).i (L) p A₄ B₄ + hessian K w₄ A₄ B₄ p) := by
  obtain ⟨hl, hv, _⟩ := fourth_sheet hx S k hz ho
  have hw : ∀ᶠ y in 𝓝 ((L) (x, z)),
      ContDiffAt ℝ ∞ (fun t => Real.log ((markedSphereMetric h₄).normSq (D).i t)) y := by
    filter_upwards [(valid_open h₅ _).eventually_mem hv] with y hy
    exact (((markedSphereMetric h₄).smooth _).contDiffAt ((valid_open h₅ _).mem_nhds hy)).log
      ((markedSphereMetric h₄).positive _ _ hy).ne'
  filter_upwards [hl.eventually_analyticAt, hl.continuousAt.eventually hw.eventually_nhds,
    leaf_weight_smooth (markedSphereMetric h₄) hx S k hl hv] with p hp hq hs
  refine ⟨hs, congrArg (fun t => (F₀ k) p * (readMetric m (D).i (L) p A₄ B₄ + t)) ?_⟩
  symm
  apply Relative.local_pull (F := (L)) (J := K) (I := Hermitian.J d₅)
    (g := fun t => Real.log ((markedSphereMetric h₄).normSq (D).i t))
    (f := w₄) EventuallyEq.rfl hs hq
    (hp.eventually_analyticAt.mono fun _ h => h.contDiffAt.restrict_scalars ℝ)
  filter_upwards [hp.eventually_analyticAt] with y hy v
  rw [hy.differentiableAt.fderiv_restrictScalars ℝ]
  exact map_smul (fderiv ℂ (L) y) Complex.I v

end Drop.Several
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
