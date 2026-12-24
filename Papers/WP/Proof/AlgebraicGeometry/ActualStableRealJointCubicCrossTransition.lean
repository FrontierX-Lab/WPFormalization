import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCrossPower
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCrossPole

/-! Pullback through any smooth change of local coordinates at the two annular scales. -/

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


theorem cross_transition (i : J₀) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} (Φ : E → V) (hΦ : ContDiffAt ℝ 1 Φ x) (hx : Φ x ∈ (Y₀).chart i)
    (ε : ℝ) (N : ℕ) {κ B : ℝ} (hκ : 0 < κ) (hB : 0 < B) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ᶠ y in 𝓝 x, Φ y ∈ interior hr i →
      ∀ (s m : ℝ) (v : E), 0 < s → s < δ → 0 < m → m ≤ 3 * s ^ 2 →
      s / 2 ≤ K.moment i (Φ y) → ‖v‖ * Real.exp (8 * κ / Real.sqrt (2 * m)) < B →
      ‖collisionAngular hr t ε i (Φ y) ![fderiv ℝ Φ y v]‖ ≤ C * m ^ N := by
  obtain ⟨C,hC,hu⟩ := K.cross_pole i hx ε
  obtain ⟨δ,D,hδ,hD,hm⟩ := Surface.Path.cross_exp_power N hκ hB
    (by positivity : 0 < 8 * Real.pi ^ 2)
  let T := ‖fderiv ℝ Φ x‖ + 1
  have ht : 0 < T := by unfold T; positivity
  refine ⟨δ,C * T * D,hδ,by positivity,?_⟩
  have hT := (hΦ.continuousAt_fderiv (by simp)).norm.eventually (gt_mem_nhds (lt_add_one _))
  filter_upwards [hΦ.continuousAt.eventually hu,hT] with y hy hT'
  intro hi s m v hs hs' hm₀ hm' hq he
  have hp := hm s m _ _ hs hs' hm₀ hm' hq (norm_nonneg _) he
  let F := Real.exp (8 * Real.pi ^ 2 / Real.sqrt (2 * K.moment i (Φ y)))
  have hF : 0 < F := Real.exp_pos _
  calc
    _ ≤ C * F * ‖fderiv ℝ Φ y v‖ := hy hi _
    _ ≤ C * F * (T * ‖v‖) := mul_le_mul_of_nonneg_left
      (((fderiv ℝ Φ y).le_opNorm v).trans (mul_le_mul_of_nonneg_right hT'.le
        (norm_nonneg _))) (by positivity)
    _ = C * T * (F * ‖v‖) := by ring
    _ ≤ C * T * (D * m ^ N) := mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := by ring

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
