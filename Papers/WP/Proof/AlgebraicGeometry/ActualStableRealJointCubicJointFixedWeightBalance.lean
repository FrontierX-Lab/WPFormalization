import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointFixedWeightSample

/-! Project the derivative of the product test and isolate its transverse flux. -/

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


private theorem weight_probe {k : ℕ} (ha : 0 < a) (hk : k < d₀) (Q T : V → Alt d₀ 2)
    (η : V → Alt d₀ 1) (G χ : V → ℝ) (y : V) (w : ℝ)
    (hg : DifferentiableAt ℝ G y) (hχ : DifferentiableAt ℝ χ y) :
    G y * (∑ j : Fin d₀, probeWeight a k j * (w *
      Weak.normal Q (positiveNode a j • η) (-(positiveNode a j • T)) χ y)) +
    χ y * (w * bendCoeff (Q y) (-(T y)) (η y) (fderiv ℝ G y) k) =
    ∑ j : Fin d₀, probeWeight a k j * (w *
      Weak.normal Q (positiveNode a j • η) (-(positiveNode a j • T)) (G * χ) y) := by
  have hf (A : Alt d₀ 2) (θ : Alt d₀ 1) :
      flux (Q y) A θ (G y • fderiv ℝ χ y + χ y • fderiv ℝ G y) =
        G y * flux (Q y) A θ (fderiv ℝ χ y) + χ y * flux (Q y) A θ (fderiv ℝ G y) := by
    simpa only [boundaryFlux,add_sub_cancel_left,flux_smul] using
      boundary_add (Q y) (Q y + A) θ (G y • fderiv ℝ χ y) (χ y • fderiv ℝ G y)
  rw [← probe_flux ha _ _ _ _ hk]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Weak.normal,Pi.neg_apply,Pi.smul_apply,Pi.mul_apply,fderiv_mul hg hχ,hf,smul_neg]
  ring

variable (E : FixedClosed hr) (G : CrossWeight hr) (H : Height (stable_succ hr))

def fixedWeightBalance (R z : ℝ) (k : ℕ) (ε : ℝ) (u : ℝ → ℝ) (l : b₀) (y : V) :=
  let i := i₀ l
  G.value i y * K.fixedBalance E H R z k ε u l y +
    (W₂) H R i y * (u (K.moment i y) * (((V₀).normalized S₀ l).realWeight y *
      bendCoeff (K.fixedBackground E z i y) (-(localized hr t ε).curvature.val i y)
        (collisionAngular hr t ε i y) (fderiv ℝ (G.value i) y) k))

theorem fixed_weight_projection (R z : ℝ) {u : ℝ → ℝ} {c : ℝ} {k : ℕ} (hk : k < d₀) (ε : ℝ)
    (hu : ContDiff ℝ 1 u) (hc : ∀ z, a / 4 ≤ z → u z = c) (l : b₀) :
    K.fixedWeightBalance E G H R z k ε u l =ᵐ[volume] fun y =>
      ∑ j : Fin d₀, probeWeight a k j *
        K.fixedWeightSample E G H R z ε u (positiveNode a j) l y := by
  filter_upwards [small_full hr l,K.fixed_projection E H R z hk ε hu hc l] with y hy hp
  by_cases hw : ((V₀).normalized S₀ l).realWeight y = 0
  · simp only [fixedWeightBalance,fixedBalance,fixedFlux,fixedCoeff,fixedEdge,
      fixedWeightSample,hw,zero_mul,mul_zero,sub_zero,add_zero,Finset.sum_const_zero]
  have he := weight_probe (g := g) (n := n) K.positive hk (K.fixedBackground E z (i₀ l))
    ((localized hr t ε).curvature.val (i₀ l)) (collisionAngular hr t ε (i₀ l))
    (G.value (i₀ l)) (K.heightCapTest H R u (i₀ l)) y (((V₀).normalized S₀ l).realWeight y)
    ((G.smooth _ _ (hy hw)).differentiableAt one_ne_zero)
    ((K.height_cap_smooth H R hu hc _ (hy hw)).differentiableAt one_ne_zero)
  simp only [fixedSample] at hp
  rw [← hp,(K.height_cap_germ H R u _ (hy hw)).self_of_nhds,Pi.mul_apply,
    Function.comp_apply] at he
  simp only [fixedWeightSample]
  rw [← he,fixedWeightBalance]
  ring

theorem fixed_weight_balance {R : ℝ} (hR : 0 < R) (z : ℝ) {k : ℕ} (hk : k < d₀)
    (ε : ℝ) {u : ℝ → ℝ} {c : ℝ} (hu : ContDiff ℝ 1 u)
    (hc : ∀ z, a / 4 ≤ z → u z = c) :
    (∀ l, Integrable (K.fixedWeightBalance E G H R z k ε u l)) ∧
      (∑ l, ∫ y, K.fixedWeightBalance E G H R z k ε u l y) = 0 := by
  have h (i : Fin d₀) := K.fixed_weight_sample E G H hR z ε hu hc (positiveNode a i)
  obtain ⟨hi,he⟩ := finite_average (probeWeight a k)
    (fun i => K.fixedWeightSample E G H R z ε u (positiveNode a i)) (fun i => (h i).1)
  have hg := K.fixed_weight_projection E G H R z hk ε hu hc
  refine ⟨fun l => (hi l).congr (hg l).symm, ?_⟩
  simp_rw [fun l => integral_congr_ae (hg l)]
  rw [he]
  exact Finset.sum_eq_zero fun i _ => by rw [(h i).2, mul_zero]



end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
