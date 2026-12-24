import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicBendCapSquare
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngleOneFactor

/-! Integrate the signed quadratic coefficient of one localized curvature in each chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology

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

open Physical OpenSmoothChartArrows MeasureTheory WP.External Weak

namespace MeasuredCut

variable {hr} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a)

def capSquareDensity (ε : ℝ) (l : b₀) (y : V) :=
  ((V₀).normalized S₀ l).realWeight y *
    capSquare (K.N.metrics.curvature 0 (i₀ l) y) ((localized hr t ε).curvature.val (i₀ l) y)

def capSquareIntegral (ε : ℝ) : ℝ := ∑ l, ∫ y, K.capSquareDensity ε l y

private def capLoss (ε x : ℝ) (l : b₀) (y : V) :=
  K.doubleSample ε ε 0 0 l y - K.doubleSample ε ε (x / a) 0 l y

private theorem cap_loss (ε x : ℝ) :
    (∀ l, Integrable (K.capLoss ε x l)) ∧
    (∑ l, ∫ y, K.capLoss ε x l y) = capVolume hr t 0 0 - capVolume hr t 0 x := by
  obtain ⟨h₀, h₁⟩ := K.sample_cap ε ε 0 0
  obtain ⟨h₂, h₃⟩ := K.sample_cap ε ε (x / a) 0
  refine ⟨fun l => (h₀ l).sub (h₂ l), ?_⟩
  have he (l : b₀) : (∫ y, K.capLoss ε x l y) =
      (∫ y, K.doubleSample ε ε 0 0 l y) - ∫ y, K.doubleSample ε ε (x / a) 0 l y :=
    integral_sub (h₀ l) (h₂ l)
  simp_rw [he]
  rw [Finset.sum_sub_distrib, h₁, h₃, add_zero, zero_mul, add_zero,
    div_mul_cancel₀ _ K.positive.ne']

theorem cap_square_density (ε : ℝ) (l : b₀) (y : V) :
    K.capSquareDensity ε l y =
      ∑ i : Fin d₀, probeWeight a 1 i *
        (K.doubleSample ε ε 0 0 l y - K.doubleSample ε ε (positiveNode a i / a) 0 l y) := by
  rw [capSquareDensity, ← probe_cap_square K.positive, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [doubleSample, zero_smul, add_zero]
  rw [capCurv, smul_neg, smul_smul, div_mul_cancel₀ _ K.positive.ne',
    sub_eq_add_neg (K.N.metrics.curvature 0 _ _), mul_left_comm, mul_sub]

theorem cap_square_sum (ε : ℝ) :
    (∀ l, Integrable (K.capSquareDensity ε l)) ∧
    K.capSquareIntegral ε =
      ∑ i : Fin d₀, probeWeight a 1 i *
        (capVolume hr t 0 0 - capVolume hr t 0 (positiveNode a i)) := by
  have h := finite_average (probeWeight (d := d₀) a 1)
    (fun i => K.capLoss ε (positiveNode a i)) (fun i => (K.cap_loss ε _).1)
  have he (l : b₀) : K.capSquareDensity ε l = fun y =>
      ∑ i : Fin d₀, probeWeight a 1 i * K.capLoss ε (positiveNode a i) l y :=
    funext (K.cap_square_density ε l)
  unfold capSquareIntegral
  simp_rw [he]
  simpa only [fun x => (K.cap_loss ε x).2] using h

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
