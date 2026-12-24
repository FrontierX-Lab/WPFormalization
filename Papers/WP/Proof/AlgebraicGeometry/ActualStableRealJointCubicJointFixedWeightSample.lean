import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCrossFixedFirstLimit
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCrossFluxWeight

/-! Weighted Stokes after adding a fixed closed form to the WP background. -/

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


variable (E : FixedClosed hr) (G : CrossWeight hr) (H : Height (stable_succ hr))
  {R : ℝ} {u : ℝ → ℝ} {c : ℝ}

def fixedWeightSample (R z ε : ℝ) (u : ℝ → ℝ) (b : ℝ) (l : b₀) (y : V) :=
  let i := i₀ l
  ((V₀).normalized S₀ l).realWeight y * Weak.normal (K.fixedBackground E z i)
    (b • collisionAngular hr t ε i) (-(b • (localized hr t ε).curvature.val i))
    (G.value i * K.heightCapTest H R u i) y

theorem fixed_weight_sample (hR : 0 < R) (z ε : ℝ) (hu : ContDiff ℝ 1 u)
    (hc : ∀ z, a / 4 ≤ z → u z = c) (b : ℝ) :
    (∀ l, Integrable (K.fixedWeightSample E G H R z ε u b l)) ∧
      (∑ l, ∫ y, K.fixedWeightSample E G H R z ε u b l y) = 0 := by
  refine test_mass (Y₀) (W₁) (FiniteCover.exchange S₀ V₀ V₀) (interior hr)
    (interior_on_arrow hr) (K.fixedBackground E z)
    (fun i => b • collisionAngular hr t ε i)
    (fun i => -(b • (localized hr t ε).curvature.val i))
    (K.fixed_background_closed E z) ?_ (K.fixed_background_compatible E z)
    ?_ ?_ (fun i => G.value i * K.heightCapTest H R u i)
    (fun i y hx => (G.smooth i y hx).mul (K.height_cap_smooth H R hu hc i hx)) ?_ ?_
  · intro i y hy
    have h := residue_weak hr t (-b) ε i hy.1 hy.2
    rw [neg_neg, neg_smul] at h
    exact h
  · intro e y hy hm
    dsimp only [Pi.smul_apply]
    rw [collisionAngular_overlap hr t ε e hy
      (section_nonzero hr t _ hm.1 hm.2.2)]
    rfl
  · intro e y hy _
    dsimp only [Pi.smul_apply, Pi.neg_apply]
    rw [(localized hr t ε).curvature.property.2.2 e y hy]
    rfl
  · intro i y hy hn
    filter_upwards [K.height_cap_off H R hR u i hy hn] with z hz
    rw [Pi.mul_apply,hz,Pi.zero_apply,mul_zero]
  intro e y hy hm
  rw [Pi.mul_apply,Pi.mul_apply,G.invariant e y hy hm,
    heightCapTest, heightCapTest, Set.indicator_of_mem hm,
    Set.indicator_of_mem ((interior_on_arrow hr e y hy).mp hm), heightWeight, heightWeight,
    small_height hr H e y hy hm, K.moment_change e y hy hm]

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
