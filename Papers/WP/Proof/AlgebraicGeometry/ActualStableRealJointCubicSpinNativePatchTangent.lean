import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinNativePatchLift
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinNativePatchAnti

/-! The Liouville tangent changes by the phase of the fibre derivative. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff Real ComplexConjugate

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory Set Forget Forget.Descent Pieces Pieces.Moving
open Collision (stable_succ dimension_succ)
open Collision.FibrePatch Forget.Fibre.System
open Physical Physical.SmoothCurves Physical.Holonomy.Goldman.Periods
namespace Drop.Genus

open WP.Geometry.Prestable Physical.Boundary Surface Surface.Sphere Forget.Fibre
open Physical.Liouville Moving.FibreIntegral Metric Surface.Variation

variable {g n : ℕ} (hr : 2 < 2 * g + n)
local notation "h₄" => stable_succ hr
local notation "h₅" => stable_succ h₄
local notation "N₄" => markedMetric h₄
local notation "U₄" => uniformizes h₄
local notation "d₄" => WP.dimension g (n + 1)
local notation "R₄" => comparisons h₄
local notation "D₄" => dimension_succ h₄
variable {i : Index (families (stable_succ hr))}
    {x : Model (WP.dimension g (n + 1))}
    (hx : x ∈ (source hr i).coordinates.domain)
    [Smooth ((domains (stable_succ hr)).curve i x).prestable.projection]
    (S : Forget.Fibre.System (forget (stable_succ hr))
      ((domains (stable_succ hr)).curve i x))
    (k : Fin S.size) {z : ℂ}
local notation "Y" => Pieces.curve (domains h₄) i x
local notation "h₀" => spin_domain hr hx
local notation "J₄" => Hermitian.J d₄
local notation "Z₄" => (ver (Model d₄) 1, ver (Model d₄) Complex.I)
local notation "K₄" => prodJ J₄
local notation "φ₄" => leafLog N₄ h₀ S k
local notation "w₄" => leafWeight N₄ h₀ S k
local notation "Λ" f:max u:max => Liouville.lift Z₄ (basePair J₄ u) (asComplex f)
local notation "Δ" => Liouville.mirror ((1, Complex.I) : ℂ × ℂ)

variable (l : Fin S.size)
local notation "χ₄" => S.familyCover R₄ h₀ D₄ (atlas h₄) (atlas h₅)
local notation "T₄" => Relative.Cover.change (χ₄) k l
local notation "F₄" => Relative.Change.F (T₄)
local notation "δ" => Relative.Change.coord (T₄)
local notation "φ₁" => leafLog N₄ h₀ S l
local notation "A₄" => area (asComplex φ₄)
local notation "A₁" => area (asComplex φ₁)


theorem spin_patch_hol (hz : z ∈ (δ).source) : AnalyticAt ℂ (F₄) (x,z) :=
  ((S.patch k).cross_overlap (S.patch l) R₄ h₀ D₄ (atlas h₄) (atlas h₅)
    (System.Motion.expand k l hz).1).1

theorem spin_patch_affine (hz : z ∈ (δ).source)
    (ho : ∀ t, (S.disk k).point z ≠ (Y).prestable.marks t) (v : Model d₄) :
    (Λ φ₁ v) (x,(δ) z) - (fderiv ℂ (F₄) (x,z) (v,0)).2 = (Λ φ₄ v) (x,z) * deriv (δ) z := by
  have ha := spin_patch_hol hr hx S k l hz
  have h := spin_patch_lift hr hx S k l hz ho v
  have hc (b : ℂ) : fderiv ℂ (δ) z b = b * deriv (δ) z := by
    rw [← mul_one b,← smul_eq_mul,map_smul,smul_eq_mul,smul_eq_mul,mul_one]
    rfl
  rw [show (v,(Λ φ₄ v) (x,z)) = (v,0) + ver (Model d₄) ((Λ φ₄ v) (x,z)) by simp [ver],
    map_add,(T₄).normal hz,ha.differentiableAt.fderiv_restrictScalars ℝ,hc] at h
  exact sub_eq_iff_eq_add.mpr (h.symm.trans (add_comm _ _))

theorem spin_patch_tangent (hz : z ∈ (δ).source)
    (ho : ∀ t, (S.disk k).point z ≠ (Y).prestable.marks t) (v : Model d₄) :
    deriv (δ) z * tangent J₄ φ₄ v (x,z) =
      conj (deriv (δ) z) * tangent J₄ φ₁ v (x,(δ) z) := by
  have hδ : AnalyticAt ℂ (δ) z := DifferentiableOn.analyticAt
    (fun w hw => ((T₄).hol w hw).differentiableWithinAt) ((δ).open_source.mem_nhds hz)
  have ha := spin_patch_hol hr hx S k l hz
  have hb : AnalyticAt ℂ (fun w => (fderiv ℂ (F₄) (x,w) (v,0)).2) z := by
    have hc : AnalyticAt ℂ (fun w => fderiv ℂ (F₄) (x,w)) z :=
      ha.fderiv.comp (analyticAt_const.prod analyticAt_id)
    exact analyticAt_snd.comp (((ContinuousLinearMap.apply ℂ (Model d₄ × ℂ)
      ((v,0) : Model d₄ × ℂ)).analyticAt _).comp hc)
  have hf := lift_smooth (spin_leaf_regular hr hx S k hz.1 ho).2.smooth Z₄ (basePair J₄ v)
  have hg := lift_smooth (spin_leaf_regular hr hx S l ((δ).map_source hz).1
    (fibre_on_overlap h₀ S k l hz ho)).2.smooth Z₄ (basePair J₄ v)
  have hh : SmoothAt (fun w => (Λ φ₄ v) (x,w)) z :=
    hf.comp z (contDiffAt_const.prodMk contDiffAt_id)
  have hi : SmoothAt (fun w => (Λ φ₁ v) (x,w)) ((δ) z) :=
    hg.comp _ (contDiffAt_const.prodMk contDiffAt_id)
  have he : ∀ᶠ w in 𝓝 z, w = 0 → z = 0 := by
    by_cases hn : z = 0
    · exact Eventually.of_forall fun _ _ => hn
    exact (eventually_ne_nhds hn).mono fun _ hw h => (hw h).elim
  have h := spin_anti_transport hδ hb hh hi (by
    filter_upwards [(δ).open_source.mem_nhds hz,he] with w hw hn
    refine spin_patch_affine hr hx S k l hw ?_ v
    intro t ht
    have hd := ball_subset_closedBall (ball_subset_ball (S.disk k).small_lt.le hw.1)
    have hw' := (S.patch k).isolated w hd t ht
    exact ho t (by rwa [hn hw',← hw']))
  rw [anti_fibre hf,anti_fibre hg] at h
  exact h

end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
