import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafWeightLaplacian


/-! Transport of scalar functions against Laplacians uses only almost-everywhere agreement. -/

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

open WP.Geometry.Prestable Physical.Boundary Surface Surface.Sphere Forget.Fibre
open Physical.Liouville Moving.FibreIntegral Metric
local notation "h₄" => (of_decide_eq_true rfl : 2 < 2 * 0 + 4)
local notation "h₅" => (of_decide_eq_true rfl : 2 < 2 * 0 + 5)
local notation "U₄" => genusZero_uniformizes h₄
local notation "d₄" => WP.dimension 0 4
local notation "d₅" => WP.dimension 0 5
local notation "Q₅" => domains h₅
local notation "B" => Model d₄ × ℂ
local notation "R₄" => comparisons h₄
local notation "D₄" => dimension_succ h₄
variable {i : Index (families h₄)} {x y : Model d₄}
local notation "Y" => Pieces.curve (domains h₄) i x
local notation "Y'" => Pieces.curve (domains h₄) i y
local notation "coords" => FramedChart.coordinates (domains h₄ i)
local notation "base" => StableMarkedFamilyOver.family (Pieces.family (domains h₄) i)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base)
local notation "oldMark" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable base)
variable (hx : x ∈ (domains h₄ i).coordinates.domain)
    [Smooth ((domains h₄).curve i x).prestable.projection]
    (S : Forget.Fibre.System (forget h₄) ((domains h₄).curve i x))
    (k : Fin S.size) {z : ℂ}
local notation "D" => System.patch S k
local notation "L" => Patch.sheet (D) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "H" => Patch.familyPoint (D) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "G" p:max => Pieces.curve (domains h₅) (Patch.i (D)) ((L) p)

local notation "K" => prodJ (Hermitian.J d₄)


local notation "J₄" => Hermitian.J d₄

variable {ι : Type} [Fintype ι] (C : Plane.Cover ι) (F : ι → ℂ → ℝ)

open Plane

theorem laplacian_transport (a b : ι)
    (he : ∀ᵐ w : ℂ, w ∈ (C.change a b).source → F a w = F b (C.change a b w)) :
    (∫ w, sourceLaplacian C F a b w) = ∫ w, targetLaplacian C F b a w := by
  let T := C.change a b
  have hl : ∀ w ∉ T.source, sourceLaplacian C F a b w = 0 := by
    intro w hw
    by_cases hi : w ∈ tsupport (C.weight a a)
    · have hu : w ∉ tsupport (C.weight a b) := fun h => hw (C.left a b ⟨hi, h⟩)
      have hv : C.weight a b w = 0 := (notMem_tsupport_iff_eventuallyEq.mp hu).self_of_nhds
      simp [sourceLaplacian, hv]
    simp [sourceLaplacian, zero_dd_outside _ _ hi]
  have hr : ∀ w ∉ T.target, targetLaplacian C F b a w = 0 := by
    intro w hw
    by_cases hi : w ∈ tsupport (C.weight b b)
    · have hu : w ∉ tsupport (C.weight b a) := fun h => hw (C.right a b ⟨hi, h⟩)
      simp [targetLaplacian, zero_dd_outside _ _ hu]
    have hv : C.weight b b w = 0 := (notMem_tsupport_iff_eventuallyEq.mp hi).self_of_nhds
    simp [targetLaplacian, hv]
  have hd (w) (hw : w ∈ T.source) := ((C.holomorphic a b w hw).restrictScalars ℝ).hasFDerivAt
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hl,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hr,
    integral_target_eq_integral_abs_det_fderiv_smul volume hd]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem T.open_source.measurableSet, ae_restrict_of_ae he] with w hw h
  have h₁ : C.weight a a =ᶠ[𝓝 w] C.weight b a ∘ T := by
    filter_upwards [T.open_source.mem_nhds hw] with y hy using (C.move _ _ y hy).2
  have h₂ := Relative.Density.coefficient (C.holomorphic a b) hw (C.smooth a a) (C.smooth b a) h₁
  change sourceLaplacian C F a b w = |(fderiv ℝ T w).det| • targetLaplacian C F b a (T w)
  rw [sourceLaplacian, targetLaplacian, (C.move a b w hw).1, h hw, dd, h₂, dd, smul_eq_mul]
  unfold T
  ring

theorem weight_cancel (hi : ∀ a, IntegrableOn (F a) (tsupport (C.weight a a)))
    (he : ∀ a b, ∀ᵐ w : ℂ, w ∈ (C.change a b).source → F a w = F b (C.change a b w)) :
    (∑ a, ∫ w, F a w * dd (C.weight a a) w) = 0 := by
  calc
    _ = ∑ a, ∑ b, ∫ w, sourceLaplacian C F a b w := by
      apply Finset.sum_congr rfl
      intro a _
      rw [← integral_finsetSum _ (fun b _ => (laplacian_terms C F hi a b).1)]
      simp only [(laplacian_sums C F a _).1]
    _ = ∑ a, ∑ b, ∫ w, targetLaplacian C F a b w := by
      simp only [fun a b => laplacian_transport C F a b (he a b)]
      rw [Finset.sum_comm]
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro a _
      rw [← integral_finsetSum _ (fun b _ => (laplacian_terms C F hi a b).2)]
      simp only [(laplacian_sums C F a _).2, integral_zero]

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
