import Papers.WP.Proof.HigherOrder.V5SourceCertificateThreshold
import Papers.WP.Proof.HigherOrder.V5ActualPoissonRControl

set_option maxHeartbeats 3000000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.Analysis
open WP.V5.Task2.HigherOrder.Remaining3
open scoped Topology

lemma gaussian_coefficient_control_enlarge {p : ℕ} {Ω U : Set ℂ} {S Bc Yc : ℂ → ℂ} {ν : ℝ}
    (L : ℕ → ℂ → ℂ) (D : GaussianOrdinaryData p Ω U S Bc Yc ν)
    (Bfe Ctilde Cn Bn CnNew BnNew : ℝ)
    (hcontrol : GaussianActualCoefficientControl L D Bfe Ctilde Cn Bn)
    (hCn : Cn ≤ CnNew) (hBn : Bn ≤ BnNew) :
    GaussianActualCoefficientControl L D Bfe Ctilde CnNew BnNew := by
  rcases hcontrol with ⟨hc,hcn,hbn,ht,hraw,haxis,ha,hbound⟩
  refine ⟨hc,hcn.trans hCn,hbn.trans hBn,ht,hraw,haxis,ha,?_⟩
  intro n Y hY
  have hp := pow_le_pow_left₀ (zero_le_one.trans hbn) hBn n
  have hm := mul_le_mul hCn hp (pow_nonneg (zero_le_one.trans hbn) n)
    (zero_le_one.trans (hcn.trans hCn))
  exact (hbound n Y hY).trans (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg _))

def GaussianCutoffControl {p : ℕ} {Ω U : Set ℂ} {S Bc Yc : ℂ → ℂ} {ν : ℝ}
    (D : GaussianOrdinaryData p Ω U S Bc Yc ν) (τ Cn : ℝ) : Prop :=
  0 < τ ∧ τ < D.radius ∧ ∀ Y ∈ D.domain,
    (∀ u : ℂ, ‖u‖ ≤ τ → ‖gaussianNormalizingW D.phase (Y,u)‖ < 2*D.radius) ∧
    ‖gaussianNormalizingW D.phase (Y,(τ:ℂ))-(τ:ℂ)‖ ≤ Cn*τ^2 ∧
    ‖gaussianNormalizingW D.phase (Y,-(τ:ℂ))+(τ:ℂ)‖ ≤ Cn*τ^2 ∧
    ∀ t ∈ Icc (0:ℝ) 1,
      ((-(τ:ℂ)+(t:ℂ)*(gaussianNormalizingW D.phase (Y,-(τ:ℂ))+(τ:ℂ)))^2).re ≥ τ^2/2 ∧
      ((gaussianNormalizingW D.phase (Y,(τ:ℂ))+
        (t:ℂ)*((τ:ℂ)-gaussianNormalizingW D.phase (Y,(τ:ℂ))))^2).re ≥ τ^2/2

lemma gaussian_cutoff_control_of_geometry (p : ℕ) (Ω U : Set ℂ) (S Bc Yc : ℂ → ℂ)
    (ν : ℝ) (D : GaussianOrdinaryData p Ω U S Bc Yc ν) (hgeo : GaussianGeometricControl D)
    (τ Cn : ℝ) (hτ : 0 < τ) (hτr : τ ≤ D.radius/32) (hCn : 2/D.radius ≤ Cn) :
    GaussianCutoffControl D τ Cn := by
  obtain ⟨hτlt,hbound⟩ := gaussian_normalizer_endpoint_geometry p Ω U S Bc Yc ν D hgeo τ hτ hτr
  refine ⟨hτ,hτlt,?_⟩
  intro Y hY
  obtain ⟨hmap,hp,hm,hpath⟩ := hbound Y hY
  have he := mul_le_mul_of_nonneg_right hCn (sq_nonneg τ)
  exact ⟨hmap,hp.trans he,hm.trans he,hpath⟩

end WP.HigherOrder.V5
