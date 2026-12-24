import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCrossFixedSample

/-! The coefficient Stokes identity before extracting the fixed background powers. -/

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


variable (E : FixedClosed hr)

def fixedFlux (z : ℝ) (k : ℕ) (ε : ℝ) (u : ℝ → ℝ) (l : b₀) (y : V) :=
  let i := i₀ l
  ((V₀).normalized S₀ l).realWeight y * (deriv u (K.moment i y) *
    bendCoeff (K.fixedBackground E z i y) (-(localized hr t ε).curvature.val i y)
      (collisionAngular hr t ε i y) (fderiv ℝ (K.moment i) y) k)

def fixedEdge (H : Height hr₁) (R z : ℝ) (k : ℕ) (ε : ℝ) (u : ℝ → ℝ) (l : b₀) (y : V) :=
  let i := i₀ l
  ((V₀).normalized S₀ l).realWeight y * (u (K.moment i y) *
    bendCoeff (K.fixedBackground E z i y) (-(localized hr t ε).curvature.val i y)
      (collisionAngular hr t ε i y) (fderiv ℝ ((W₂) H R i) y) k)

def fixedCoeff (z : ℝ) (k : ℕ) (ε : ℝ) (l : b₀) (y : V) :=
  let i := i₀ l
  let Q := K.fixedBackground E z i y
  ((V₀).normalized S₀ l).realWeight y * ∑ j : Fin d₀, probeWeight a k j *
    (liouville Q - liouville (Q - positiveNode a j • (localized hr t ε).curvature.val i y))

theorem fixed_coeff_order (z : ℝ) {k : ℕ} (hk : k < d₀) (ε : ℝ) (l : b₀) (y : V) :
    K.fixedCoeff E z k ε l y = ((V₀).normalized S₀ l).realWeight y *
      -orderVolume (K.fixedBackground E z (i₀ l) y)
        (-(localized hr t ε).curvature.val (i₀ l) y) (k + 1) := by
  rw [fixedCoeff,probe_cap_order K.positive hk]

variable (H : Height (stable_succ hr)) (R : ℝ) {u : ℝ → ℝ} {c : ℝ}

def fixedBalance (z : ℝ) (k : ℕ) (ε : ℝ) (u : ℝ → ℝ) (l : b₀) (y : V) :=
  (W₂) H R (i₀ l) y * K.fixedFlux E z k ε u l y + K.fixedEdge E H R z k ε u l y -
    (W₂) H R (i₀ l) y * (u (K.moment (i₀ l) y) * K.fixedCoeff E z k ε l y)

theorem fixed_projection (z : ℝ) {k : ℕ} (hk : k < d₀) (ε : ℝ) (hu : ContDiff ℝ 1 u)
    (hc : ∀ z, a / 4 ≤ z → u z = c) (l : b₀) :
    K.fixedBalance E H R z k ε u l =ᵐ[volume] fun y =>
      ∑ j : Fin d₀, probeWeight a k j * K.fixedSample E H R z ε u (positiveNode a j) l y := by
  filter_upwards [small_full hr l] with y hy
  by_cases hw : ((V₀).normalized S₀ l).realWeight y = 0
  · simp only [fixedBalance, fixedFlux, fixedEdge, fixedCoeff, fixedSample,
      hw, zero_mul, mul_zero, add_zero, sub_zero, Finset.sum_const_zero]
  have hg := K.height_cap_germ H R u (i₀ l) (hy hw)
  obtain ⟨hp,hd⟩ := K.cap_profile hu hc (i₀ l) (hy hw)
  have hh := height_smooth H R (hy hw)
  simp only [fixedBalance, fixedFlux, fixedEdge, fixedCoeff, fixedSample,
    Weak.normal, Pi.smul_apply, Pi.neg_apply, hg.fderiv_eq, hg.self_of_nhds,
    fderiv_mul (hh.differentiableAt one_ne_zero) (hp.differentiableAt one_ne_zero),
    Pi.mul_apply, hd, Function.comp_apply]
  exact cap_bend_probe K.positive hk _ _ _ _ _ _ _ _ _

theorem fixed_flux_balance {R : ℝ} (hR : 0 < R) {k : ℕ} (hk : k < d₀)
    (ε : ℝ) (hu : ContDiff ℝ 1 u)
    (hc : ∀ z, a / 4 ≤ z → u z = c) (z : ℝ) :
    (∀ l, Integrable (K.fixedBalance E H R z k ε u l)) ∧
      (∑ l, ∫ y, K.fixedBalance E H R z k ε u l y) = 0 := by
  have h (i : Fin d₀) := K.fixed_sample E H hR z ε hu hc (positiveNode a i)
  obtain ⟨hi,he⟩ := finite_average (probeWeight a k)
    (fun i => K.fixedSample E H R z ε u (positiveNode a i)) (fun i => (h i).1)
  have hg := K.fixed_projection E H R z hk ε hu hc
  refine ⟨fun l => (hi l).congr (hg l).symm, ?_⟩
  simp_rw [fun l => integral_congr_ae (hg l)]
  rw [he]
  exact Finset.sum_eq_zero fun i _ => by rw [(h i).2, mul_zero]



end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
