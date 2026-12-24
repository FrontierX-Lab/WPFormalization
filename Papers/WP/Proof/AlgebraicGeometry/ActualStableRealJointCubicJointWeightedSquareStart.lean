import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicTwoMass
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointFixedWeightActual
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicTwoPencil

/-! Remove the height cutoff after transporting the first curvature square to the fast atlas. -/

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

variable {hr} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a) (E : FixedClosed hr)

local notation "W₂" => heightWeight (hr := hr)

theorem pencil_height_limit (G W : CrossWeight hr) (H : Height hr₁)
    (hc : ∀ i, ContinuousOn (E.form i) ((Y₀).chart i)) (p : ℕ) :
    let f := fun (l : b₀) (y : V) => W.value (i₀ l) y * (G.value (i₀ l) y *
      (((V₀).normalized S₀ l).realWeight y *
        orderVolume (K.N.metrics.curvature 0 (i₀ l) y) (E.form (i₀ l) y) p))
    (∀ R l, Integrable fun y => (W₂) H R (i₀ l) y * f l y) ∧
    Tendsto (fun R => ∑ l, ∫ y, (W₂) H R (i₀ l) y * f l y)
      atTop (𝓝 (coveredMass hr (K.pencilDensity E G W p))) := by
  intro f
  have hi (l : b₀) := (W.height_limit H l
    (G.integrable_mul l (K.fixed_degree_integrable E.form hc l p)
      (by intro y hy; rw [hy, zero_mul]))
    (by intro y hy; rw [hy, zero_mul, mul_zero])).2
  have he : coveredMass hr (K.pencilDensity E G W p) = ∑ l, ∫ y, f l y := by
    refine Finset.sum_congr rfl fun l _ => ?_
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only [pencilDensity, f]
    ring
  rw [he]
  exact ⟨fun R l => (hi l).1 R, tendsto_finsetSum Finset.univ (fun l _ => (hi l).2)⟩

theorem weighted_square_start {u : Fin n} {b : ℝ} (L : MeasuredCut hr u b)
    (hK : ActualReflection hr₁ K.J) (hL : ActualReflection hr₁ L.J)
    (H : Height hr₁) (hc : ∀ i, ContinuousOn (E.form i) ((Y₀).chart i))
    (τ : Equiv.Perm (Fin (n + 1))) {s : ℝ} (hs : 0 < s)
    (hu : 3 * s ≤ b / 4) (hv : 3 * s ^ 2 ≤ a / 4) :
    let W := K.fixedOtherRise L hK hL τ hs hu
    let G := K.crossRise (pow_pos hs 2) hv 2
    let f := fun (l : b₀) (y : V) => W.value (i₀ l) y *
      (iteratedDeriv 2 (rise (s ^ 2)) (K.moment (i₀ l) y) *
        (((V₀).normalized S₀ l).realWeight y *
          orderVolume (K.N.metrics.curvature 0 (i₀ l) y) (E.form (i₀ l) y) 2))
    (∀ R l, Integrable fun y => (W₂) H R (i₀ l) y * f l y) ∧
    Tendsto (fun R => ∑ l, ∫ y, (W₂) H R (i₀ l) y * f l y)
      atTop (𝓝 (coveredMass hr (K.pencilDensity E G W 2))) :=
  K.pencil_height_limit E (K.crossRise (pow_pos hs 2) hv 2)
    (K.fixedOtherRise L hK hL τ hs hu) H hc 2

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
