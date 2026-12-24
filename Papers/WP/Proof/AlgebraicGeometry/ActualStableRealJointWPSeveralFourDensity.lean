import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSeveralFourPull
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSeveralFourQuotient


/-! The vertical and top coefficients have the same Jacobian on punctured overlaps. -/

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
open Physical.Liouville Moving.FibreIntegral Metric
variable {qₙ : ℕ}
local notation "h₄" => (Surface.Sphere.Universal.stable_count qₙ)
local notation "h₅" => stable_succ h₄
local notation "N₄" => (markedSphereMetric h₄)
local notation "U₄" => genusZero_uniformizes h₄
local notation "d₄" => WP.dimension 0 (qₙ + 3)
local notation "d₅" => WP.dimension 0 ((qₙ + 3) + 1)
local notation "Q₅" => domains h₅
local notation "B" => Model d₄ × ℂ
local notation "R₄" => comparisons h₄
local notation "D₄" => dimension_succ h₄
variable {i : Index (families (Surface.Sphere.Universal.stable_count qₙ))}
    {x y : Model (WP.dimension 0 (qₙ + 3))}
local notation "Y" => Pieces.curve (domains h₄) i x
local notation "Y'" => Pieces.curve (domains h₄) i y
local notation "coords" => FramedChart.coordinates (domains h₄ i)
local notation "base" => StableMarkedFamilyOver.family (Pieces.family (domains h₄) i)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base)
local notation "oldMark" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable base)
variable (hx : x ∈ (domains (Surface.Sphere.Universal.stable_count qₙ) i).coordinates.domain)
    [Smooth ((domains (Surface.Sphere.Universal.stable_count qₙ)).curve i x).prestable.projection]
    (S : Forget.Fibre.System (forget (Surface.Sphere.Universal.stable_count qₙ)) ((domains
      (Surface.Sphere.Universal.stable_count qₙ)).curve i x))
    (k : Fin S.size) {z : ℂ}
local notation "D" => System.patch S k
local notation "L" => Patch.sheet (j := i) (x := x) (D) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "H" => Patch.familyPoint (j := i) (x := x) (D) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "G" p:max => Pieces.curve (domains h₅) (Patch.i (D)) ((L) p)

local notation "K" => prodJ (Hermitian.J d₄)


local notation "J₄" => Hermitian.J d₄
local notation "A₄" => ver (Model d₄) 1
local notation "B₄" => ver (Model d₄) Complex.I
local notation "Z₄" => (A₄, B₄)
local notation "φ₄" => leafLog N₄ hx S k
local notation "w₄" => leafWeight N₄ hx S k


variable (l : Fin S.size)
local notation "χ₄" => S.familyCover R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "T₄" => Relative.Cover.change (χ₄) k l
local notation "F₄" => Relative.Change.F (T₄)
local notation "L₁" => Patch.sheet (S.patch l) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "H₁" => Patch.familyPoint (S.patch l) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "w₁" => leafWeight N₄ hx S l
local notation "φ₁" => leafLog N₄ hx S l


open Relative

theorem fourth_overlap_density (hz : z ∈ (T₄).coord.source)
    (ho : ∀ t, (S.disk k).point z ≠ (Y).prestable.marks t) (u v : Model d₄) :
    let R := |(fderiv ℝ (T₄).coord z).det|
    let p := (x, (T₄).coord z)
    hessian K w₄ A₄ B₄ (x, z) = R * hessian K w₁ A₄ B₄ p ∧
      twoTwo (hessian K w₄) (hessian K w₄) (hor u) (hor v) A₄ B₄ (x, z) =
        R * twoTwo (hessian K w₁) (hessian K w₁) (hor u) (hor v) A₄ B₄ p := by
  let T := T₄
  let d := fderiv ℝ T.F (x, z)
  obtain ⟨hg, h', _⟩ := fourth_sheet hx S l ((T₄).coord.map_source hz).1
    (fourth_on_overlap hx S k l hz ho)
  obtain ⟨b, hb, he⟩ := extend_germ (leaf_weight_smooth N₄ hx S l hg h')
  let W := extDeriv (dc K b)
  have hw (a c : B) : hessian K w₁ a c (x, T.coord z) = coefficients W a c (x, T.coord z) := by
    rw [← total_germ he, show coefficients W = _ from read_hessian K hb]
  have hp (a c : B) :
      hessian K w₄ a c (x, z) = coefficients W (d a) (d c) (x, T.coord z) := by
    rw [fourth_total_pull hx S k l hz ho, T.fibre z hz, hw]
  dsimp only
  constructor
  · rw [hp, hw, (T.hol z hz).fderiv_restrictScalars ℝ]
    unfold d
    rw [T.normal hz, T.normal hz]
    let V' := (W (x, T.coord z)).toAlternatingMap.compLinearMap
      (ContinuousLinearMap.inr ℝ (Model d₄) ℂ).toLinearMap
    have hv (r s : ℂ) : V' ![r, s] = W (x, T.coord z) ![ver (Model d₄) r, ver (Model d₄) s] := by
      change W _ (⇑(ContinuousLinearMap.inr ℝ (Model d₄) ℂ) ∘ ![r, s]) = _
      congr 1
      funext j
      fin_cases j <;> rfl
    have hq := Density.area V' (fderiv ℂ T.coord z)
    rw [hv, hv] at hq
    exact hq
  have hd : twoTwo (hessian K w₄) (hessian K w₄) (hor u) (hor v) A₄ B₄ (x, z) =
      twoTwo (coefficients W) (coefficients W)
        (d (hor u)) (d (hor v)) (d A₄) (d B₄) (x, T.coord z) := by
    simp only [twoTwo, hp]
  have hq : twoTwo (hessian K w₁) (hessian K w₁) (hor u) (hor v) A₄ B₄ (x, T.coord z) =
      twoTwo (coefficients W) (coefficients W) (hor u) (hor v) A₄ B₄ (x, T.coord z) := by
    simp only [twoTwo, hw]
  rw [hd, hq, read_wedge, read_wedge, (T.hol z hz).fderiv_restrictScalars ℝ]
  unfold d
  rw [T.normal hz, T.normal hz]
  have hv := volume_change (actualRealContinuousWedge 2 2 (W (x, T.coord z))
    (W (x, T.coord z))).toAlternatingMap (d (hor u)) (d (hor v)) (fderiv ℂ T.coord z)
  unfold d at hv
  rw [T.tangent hz, T.tangent hz] at hv
  exact hv

end Drop.Several
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
