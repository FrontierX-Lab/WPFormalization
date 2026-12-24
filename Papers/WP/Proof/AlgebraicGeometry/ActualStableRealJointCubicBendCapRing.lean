import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicBendCapLimit
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicBendLinear

/-! Read the signed cap square from the term containing a single curvature on the ring. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology Filter
open scoped _root_.Topology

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
local notation "V" => RealModel d₀
local notation "b₀" => Fin (Exists.choose (finite hr))
local notation "i₀" b:max => Cutoff.target (FiniteCover.piece V₀ b)

open Physical OpenSmoothChartArrows MeasureTheory WP.External Weak

namespace MeasuredCut

variable {hr} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a)

/-- The compact angular form and its exterior derivative on the radial ring. -/
def capSquareRing (ε δ : ℝ) (l : b₀) (y : V) : ℝ :=
  let i := i₀ l
  ((V₀).normalized S₀ l).realWeight y *
    bendLinear (K.N.metrics.curvature 0 i y) (collisionAngular hr t ε i y)
      (fderiv ℝ (K.radialCut δ i) y) (-(localized hr t ε).curvature.val i y)

def capSquareRingIntegral (ε δ : ℝ) := ∑ l, ∫ y, K.capSquareRing ε δ l y

theorem cap_square_ring (ε δ : ℝ) (l : b₀) (y : V) :
    K.capSquareRing ε δ l y = ∑ i : Fin d₀,
      probeWeight a 1 i * K.levelCapFlux (positiveNode a i) ε δ l y := by
  have hd : 1 < d₀ := by
    have hs := K.stable
    unfold WP.dimension
    omega
  rw [capSquareRing]
  rw [← bendCoeff_one, ← probe_flux K.positive _ _ _ _ hd, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [levelCapFlux, capCurv, outerAngle, Pi.smul_apply, smul_neg, smul_neg,
    smul_smul, smul_smul, div_mul_cancel₀ _ K.positive.ne', mul_left_comm]

theorem cap_square_ring_limit {ε : ℝ} (he : 0 < ε) :
    (∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ l, Integrable (K.capSquareRing ε δ l)) ∧
    Tendsto (K.capSquareRingIntegral ε) (𝓝[>] (0 : ℝ)) (𝓝 (K.capSquareIntegral ε)) := by
  have hδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i : Fin d₀, ∀ l,
      Integrable (K.levelCapFlux (positiveNode a i) ε δ l) :=
    eventually_all.mpr fun i => (K.level_cap_read (positiveNode a i) he).1
  have h (δ : ℝ) (hδ' : ∀ i : Fin d₀, ∀ l, Integrable (K.levelCapFlux (positiveNode a i) ε δ l)) :
      (∀ l, Integrable (K.capSquareRing ε δ l)) ∧
      K.capSquareRingIntegral ε δ =
        ∑ i : Fin d₀, probeWeight a 1 i * ∑ l, ∫ y, K.levelCapFlux (positiveNode a i) ε δ l y := by
    have hw (l : b₀) : K.capSquareRing ε δ l = fun y =>
        ∑ i : Fin d₀, probeWeight a 1 i * K.levelCapFlux (positiveNode a i) ε δ l y :=
      funext (K.cap_square_ring ε δ l)
    unfold capSquareRingIntegral
    simp_rw [hw]
    exact finite_average (probeWeight a 1) (fun i => K.levelCapFlux (positiveNode a i) ε δ) hδ'
  refine ⟨hδ.mono fun δ hd => (h δ hd).1, ?_⟩
  rw [(K.cap_square_sum ε).2]
  have ht := tendsto_finsetSum Finset.univ fun i : Fin d₀ => fun _ =>
    ((K.level_cap_read (positiveNode a i) he).2).const_mul (probeWeight a 1 i)
  exact ht.congr' (hδ.mono fun δ hd => (h δ hd).2.symm)

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
