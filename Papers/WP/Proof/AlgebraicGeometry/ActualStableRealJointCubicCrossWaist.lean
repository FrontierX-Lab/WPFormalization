import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCrossTransition
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCrossExp

/-! A common comparison field for one active axis and every transverse angular test. -/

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
local notation "V₀" => cover hr
local notation "d₀" => WP.dimension g (n + 1)
local notation "V" => RealModel d₀
local notation "b₀" => Fin (Exists.choose (finite hr))
local notation "i₀" b:max => Cutoff.target (FiniteCover.piece V₀ b)

open Physical OpenSmoothChartArrows WP.External Weak Physical.Boundary

namespace MeasuredCut

variable {hr} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a)

local notation "hr₁" => stable_succ hr
local notation "Y₀" => realDiagram S₀
local notation "J₀" => Index (families hr₁)


local notation "Jv" v:max => Physical.SmoothCurves.rotation d₀ v
local notation "Vd" g:max n:max => RealModel (WP.dimension g (n + 1))

set_option maxHeartbeats 850000 in
-- The inner and outer chart dimensions and marking data are independent.
theorem cross_waist (i : J₀) {x : V} (hx : x ∈ (Y₀).chart i)
    (hK : ActualReflection hr₁ K.J) (hN : GoodPotential hr₁ K.N)
    (hz : (sectionAt hr t).coord i x = 0) (ε : ℝ) (N : ℕ) :
    ∃ (Y : V → V) (δ C D : ℝ), 0 < δ ∧ 0 < C ∧ 0 < D ∧
      (∀ᶠ y in 𝓝 x, y ∈ K.strip i → K.moment i y < δ →
        let m := K.moment i y
        let θ := collisionAngular hr t ε i y
        let E' := -(localized hr t ε).curvature.val i y
        fderiv ℝ ((forget hr).chartMap i) y (Y y) = 0 ∧
        ‖Y y‖ ≤ C * m ^ N ∧ ‖θ ![Y y] - 1‖ ≤ C * m ^ N ∧
        ‖capSlot E' (Y y)‖ ≤ C * m ^ N ∧
        ∀ v, (K.spinGap i y (Y y) v) ^ 2 ≤ D * m ^ N * K.N.metrics.curvature 0 i y ![v, Jv v]) ∧
      ∀ {g' n' : ℕ} {h : 2 < 2 * g' + n'} {u : Fin n'} {a' : ℝ}
        (L : MeasuredCut h u a') (j : Index (families (stable_succ h))) (Φ : V → Vd g' n'),
        ContDiffAt ℝ 1 Φ x → Φ x ∈ (realDiagram (arrows h)).chart j →
        ∀ (η : ℝ) (M : ℕ), ∃ d B : ℝ, 0 < d ∧ 0 < B ∧
          ∀ᶠ y in 𝓝 x, y ∈ interior hr i → Φ y ∈ interior h j →
            ∀ s : ℝ, 0 < s → s < d → K.moment i y ≤ 3 * s ^ 2 → s / 2 ≤ L.moment j (Φ y) →
              ‖collisionAngular h u η j (Φ y) ![fderiv ℝ Φ y (Y y)]‖ ≤ B * K.moment i y ^ M := by
  obtain ⟨Y,δ,C,D,κ,B,hδ,hC,hD,hκ,hB,hY⟩ :=
    Surface.Realizable.waist_local_exp hr i hx t K hK hN hz ε N
  refine ⟨Y,δ,C,D,hδ,hC,hD,?_,?_⟩
  · filter_upwards [hY] with y hy hi hm
    obtain ⟨hu,_,hs⟩ := hy hi hm
    exact ⟨hu,hs⟩
  intro g' n' h u a' L j Φ hΦ hx' η M
  obtain ⟨d,F,hd,hF,hh⟩ := L.cross_transition j Φ hΦ hx' η M hκ hB
  have ha := K.positive
  refine ⟨min d (min 1 (min δ (a / 2) / 3)),F,by positivity,hF,?_⟩
  filter_upwards [hY,hh] with y hy hv hi hj s hs hs' hm hq
  obtain ⟨hd',ht⟩ := lt_min_iff.mp hs'
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp ht
  have hsmall : K.moment i y < min δ (a / 2) :=
    hm.trans_lt ((show 3 * s ^ 2 ≤ 3 * s by nlinarith).trans_lt
      ((lt_div_iff₀' (by norm_num : (0 : ℝ) < 3)).mp h₂))
  obtain ⟨hm',hm''⟩ := lt_min_iff.mp hsmall
  exact hv hj s _ _ hs hd' (K.moment_pos i hi) hm hq (hy ⟨hi,hm''⟩ hm').2.1

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
