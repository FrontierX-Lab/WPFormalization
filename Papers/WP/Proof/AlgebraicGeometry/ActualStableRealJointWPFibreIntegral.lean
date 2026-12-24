import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreDensity

/-! Direct change of variables for the hyperbolic fibre integral outside the finite old labels. -/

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
namespace Drop

attribute [local instance] finiteType
local notation "hr₁" => stable_succ hr
local notation "V" => RealModel (WP.dimension g n)
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n
local notation "c₀" => complexify d₀
local notation "R₀" => comparisons hr
local notation "D₀" => dimension_succ hr

open scoped Real


open Physical.Boundary
local notation "d₁" => WP.dimension g (n + 1)
local notation "R₁" => comparisons hr₁
local notation "J₁" => Index (families hr₁)

variable {hr} (μ : SourceMetric hr) (N : InteriorSource hr)
    {W : NormalWindows (frames hr)} (hW : AdaptedWindows W)
    {i : Index (families hr)} {x : RealModel (WP.dimension g n)}

local notation "Y" => Pieces.curve (domains hr) i (c₀ x)
local notation "Sys" => Forget.Fibre.System (forget hr) (Y)

open Moving.FibreIntegral Moving.FibreIntegral.Relative.Density

open Forget.Fibre Physical.Liouville

open Surface
variable (U : UniformizesCurves hr)

variable (hx : x ∈ smoothOpen hr i) (S : Forget.Fibre.System (forget hr) ((domains hr).curve i
  (complexify (WP.dimension g n) x)))
    {l : Index (families hr)} {y : RealModel (WP.dimension g n)} (hy : y ∈ smoothOpen hr l)
    (T : Forget.Fibre.System (forget hr) ((domains hr).curve l (complexify (WP.dimension g n) y)))
    (α : (domains hr).curve l (complexify (WP.dimension g n) y) ⟶ (domains hr).curve i
      (complexify (WP.dimension g n) x))

local notation "M" => System.along α T
local notation "D" k:max => System.disk S k
local notation "E" r:max => System.disk T r
local notation "R" r:max => System.disk (M) r
local notation "δ" k:max r:max => Disk.change (Disk.small (D k)) (Disk.small (R r))

theorem raw_change (k : Fin S.size) (r : Fin T.size) (z : ℂ)
    (hz : z ∈ (δ k r).source) (hn : z ≠ 0) (hn' : (δ k r) z ≠ 0) :
    rawDensity μ U hx S k z * (M).externalWeight (D k) r z =
      |(fderiv ℝ (δ k r) z).det| * (rawDensity μ U hy T r ((δ k r) z) *
        S.externalWeight (R r) k ((δ k r) z)) := by
  let _ := hx.2
  let _ := hy.2
  obtain ⟨hd, he⟩ := S.mixed_expand (M) k r hz
  obtain ⟨ht, hp⟩ := (D k).moves (R r) hd
  rw [he] at ht hp
  have ho := fun (j : Fin n) (h : (D k).point z = (Y).prestable.marks j) =>
    hn ((S.patch k).isolated z (Metric.ball_subset_closedBall hd.1) j h)
  have hv : fibreRatio μ (S.patch k) U z = fibreRatio μ (T.patch r) U ((δ k r) z) :=
    ratio_equal μ (S.patch k) U ((M).patch r) hd.1 ht hp ho
  have hd' : (D k).transfer (R r) =ᶠ[𝓝 z] (δ k r) :=
    ((δ k r).open_source.eventually_mem hz).mono fun _ h => (S.mixed_expand (M) k r h).2
  have hm : |(fderiv ℝ (δ k r) z).det| = Complex.normSq (deriv ((D k).transfer (R r)) z) := by
    have hh := ((D k).small.transfer_analytic (R r).small hz).differentiableAt
    change DifferentiableAt ℂ (δ k r) z at hh
    rw [hh.fderiv_restrictScalars ℝ, Plane.determinant, hd'.deriv_eq]
    rfl
  have hc : Real.exp (hyperbolicLog hr U (D k) z) =
      Real.exp (hyperbolicLog hr U (E r) ((δ k r) z)) * |(fderiv ℝ (δ k r) z).det| := by
    rw [hm, ← he]
    apply hyperbolic_change hr U U (D k) (E r) α hd
    intro j h
    change (E r).point ((D k).transfer (R r) z) = _ at h
    rw [he] at h
    exact hn' ((T.patch r).isolated _ (Metric.ball_subset_closedBall ht) j h)
  have h := S.external_change (M) k r hz
  have hl : (M).externalWeight (D k) r z = T.weight r r ((δ k r) z) :=
    h.1.trans (T.along_weight α r r _)
  have hr' : S.weight k k z = S.externalWeight (R r) k ((δ k r) z) := h.2
  rw [rawDensity, rawDensity, hl, hr', hv, hc,
    S.isomorphic_reading T α R₀ hx.1 hy.1 D₀ (atlas hr) (atlas hr₁) μ k r z hz]
  ring

include α in
theorem raw_integral_iso
    (hs : ∀ k, Integrable (rawDensity μ U hx S k))
    (ht : ∀ r, Integrable (rawDensity μ U hy T r)) :
    (∑ k, ∫ z, rawDensity μ U hx S k z) = ∑ r, ∫ z, rawDensity μ U hy T r z := by
  exact Forget.Fibre.System.punctured S T α _ _ hs ht (fun _ _ h => left_ne_zero_of_mul h)
    (fun _ _ h => left_ne_zero_of_mul h) (raw_change μ U hx S hy T α)

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
