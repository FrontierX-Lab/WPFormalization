import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeMomentProjection

/-! The exact Stokes identity on the height truncation, coefficient by coefficient. -/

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

theorem height_cap_balance (H : Height hr₁) {R : ℝ} (hR : 0 < R) {k : ℕ} (hk : k < d₀)
    (ε : ℝ) {u : ℝ → ℝ} {c : ℝ} (hu : ContDiff ℝ 1 u)
    (hc : ∀ z, a / 4 ≤ z → u z = c) :
    (∀ l, Integrable (K.heightCapBalance H R k ε u l)) ∧
      (∑ l, ∫ y, K.heightCapBalance H R k ε u l y) = 0 := by
  have h (i : Fin d₀) := K.height_cap_sample H hR ε hu hc (positiveNode a i)
  obtain ⟨hi,he⟩ := finite_average (probeWeight a k)
    (fun i => K.heightCapSample H R ε u (positiveNode a i)) (fun i => (h i).1)
  have hg := K.height_cap_projection H R hk ε hu hc
  refine ⟨fun l => (hi l).congr (hg l).symm, ?_⟩
  simp_rw [fun l => integral_congr_ae (hg l)]
  rw [he]
  exact Finset.sum_eq_zero fun i _ => by rw [(h i).2, mul_zero]

theorem height_cap_coeff_integrable (k : ℕ) (ε : ℝ) (l : b₀) :
    Integrable (K.heightCapCoeff k ε l) := by
  have h (i : Fin d₀) (y : V) :
      K.doubleSample ε ε (positiveNode a i / a) 0 l y =
        ((V₀).normalized S₀ l).realWeight y *
          liouville (K.N.metrics.curvature 0 (i₀ l) y -
            positiveNode a i • (localized hr t ε).curvature.val (i₀ l) y) := by
    rw [doubleSample, zero_smul, add_zero, capCurv, smul_neg, smul_smul,
      div_mul_cancel₀ _ K.positive.ne', sub_eq_add_neg]
  have he : K.heightCapCoeff k ε l = fun y =>
      ∑ i : Fin d₀, probeWeight a k i *
        (K.doubleSample ε ε 0 0 l y - K.doubleSample ε ε (positiveNode a i / a) 0 l y) := by
    funext y
    rw [heightCapCoeff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h, doubleSample, zero_smul, add_zero, add_zero, mul_left_comm, mul_sub]
  rw [he]
  exact integrable_finsetSum _ fun i _ => (((K.sample_cap ε ε 0 0).1 l).sub
    ((K.sample_cap ε ε (positiveNode a i / a) 0).1 l)).const_mul _

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
