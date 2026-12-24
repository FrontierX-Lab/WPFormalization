import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeMoment

/-! Smoothness of an eventually constant moment profile and the height test. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology Filter MeasureTheory
open scoped _root_.Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Forget Pieces Forget.Descent WP.External.TopPairing
open Collision (stable_succ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)

namespace Drop

attribute [local instance] finiteType
local notation "S₀" => arrows hr
local notation "Y₀" => realDiagram S₀
local notation "V₀" => cover hr
local notation "d₀" => WP.dimension g (n + 1)
local notation "hr₁" => stable_succ hr
local notation "J₀" => Index (families hr₁)
local notation "W₁" => FiniteCover.tracePartition S₀ V₀
local notation "V" => RealModel d₀
local notation "b₀" => Fin (Exists.choose (finite hr))
local notation "i₀" b:max => Cutoff.target (FiniteCover.piece V₀ b)

open Physical OpenSmoothChartArrows WP.External Weak Physical.Boundary

namespace MeasuredCut

variable {hr} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a)


local notation "W₂" => heightWeight (hr := hr)

variable {u : ℝ → ℝ} {c : ℝ} (H : Height (stable_succ hr)) (R : ℝ)

theorem cap_profile (hu : ContDiff ℝ 1 u) (hc : ∀ z, a / 4 ≤ z → u z = c)
    (i : J₀) {y : V} (hy : y ∈ interior hr i) :
    ContDiffAt ℝ 1 (u ∘ K.moment i) y ∧
      fderiv ℝ (u ∘ K.moment i) y = deriv u (K.moment i y) • fderiv ℝ (K.moment i) y := by
  rcases K.band i hy with h|h
  · have ha := K.positive
    have he : u ∘ K.moment i =ᶠ[𝓝 y] fun _ => c :=
      h.mono fun z hz => hc _ (le_trans (by linarith : a / 4 ≤ a) hz)
    have hh : u =ᶠ[𝓝 (K.moment i y)] fun _ => c := by
      filter_upwards [le_mem_nhds (show a / 4 < K.moment i y by linarith [h.self_of_nhds])]
        with z hz using hc z hz
    refine ⟨contDiffAt_const.congr_of_eventuallyEq he, ?_⟩
    rw [he.fderiv_eq, hh.deriv_eq, deriv_const, fderiv_const_apply, zero_smul]
  exact ⟨hu.contDiffAt.comp y h,
    ((hu.differentiable one_ne_zero _).hasDerivAt.comp_hasFDerivAt y
      (h.differentiableAt one_ne_zero).hasFDerivAt).fderiv⟩

theorem height_cap_germ (u : ℝ → ℝ) (i : J₀) {y : V} (hy : y ∈ interior hr i) :
    K.heightCapTest H R u i =ᶠ[𝓝 y] (W₂) H R i * (u ∘ K.moment i) := by
  filter_upwards [(interior_open hr i).eventually_mem hy] with z hz
  exact Set.indicator_of_mem hz _

theorem height_cap_smooth (hu : ContDiff ℝ 1 u) (hc : ∀ z, a / 4 ≤ z → u z = c)
    (i : J₀) {y : V} (hy : y ∈ interior hr i) :
    ContDiffAt ℝ 1 (K.heightCapTest H R u i) y :=
  ((height_smooth H R hy).mul (K.cap_profile hu hc i hy).1).congr_of_eventuallyEq
    (K.height_cap_germ H R u i hy)

theorem height_cap_off (hR : 0 < R) (u : ℝ → ℝ)
    (i : J₀) {y : V} (hy : y ∈ (Y₀).chart i) (hn : y ∉ interior hr i) :
    K.heightCapTest H R u i =ᶠ[𝓝 y] 0 := by
  filter_upwards [small_diverges hr H i y hy hn (2 * R)] with z hz
  by_cases h : z ∈ interior hr i
  · rw [heightCapTest, Set.indicator_of_mem h, heightWeight, rise_right hR (hz h),
      sub_self, zero_mul, Pi.zero_apply]
  exact Set.indicator_of_notMem h _

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
