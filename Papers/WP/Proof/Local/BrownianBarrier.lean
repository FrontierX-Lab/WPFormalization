import Papers.WP.Proof.Local.BrownianExpectedDrift

/-! A pair of supermartingale bounds and a small terminal expectation.
The potential pays simultaneously for the expected occupation of the
compact test and the absolute value of the drift of that test. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory InnerProductSpace
open scoped UpperHalfPlane MatrixGroups NNReal ENNReal Topology ContDiff Manifold

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ]

local notation "Q" => OrbitSurface Γ
local notation "Ω" => NativeBrownianPath Γ

local instance BrownianBarrierMeasurable : MeasurableSpace Ω := borel Ω
local instance BrownianBarrierBorel : BorelSpace Ω := ⟨rfl⟩

namespace BrownianEstimates

structure Barrier (ν : Measure Ω) (K : Set Q) where
  F : Q → ℝ
  v : Q → ℝ
  c : ℝ
  hc : 0 < c
  hF : Continuous F
  hv : Continuous v
  hF01 : ∀ q, F q ∈ Icc (0 : ℝ) 1
  hv01 : ∀ q, v q ∈ Icc (0 : ℝ) 1
  hK : ∀ q ∈ K, v q = 1
  dec {a b : ℝ≥0} (hab : a ≤ b) {U : Set Ω}
    (hu : MeasurableSet[nativeBrownianFiltration Γ a] U) :
    (∫ w in U, F (w b) ∂ν) ≤ ∫ w in U, F (w a) ∂ν
  comp {a b : ℝ≥0} (hab : a ≤ b) {U : Set Ω}
    (hu : MeasurableSet[nativeBrownianFiltration Γ a] U) :
    (∫ w in U, F (w b) ∂ν) + c * (∫ w in U, v (w a) ∂ν) ≤
      (∫ w in U, F (w a) ∂ν) + c * (∫ w in U, v (w b) ∂ν)
  small (s : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ t ≥ s, (∫ w, v (w t) ∂ν) < ε

private theorem small_terminal (ν : Measure Ω) [IsProbabilityMeasure ν]
    {v g : Q → ℝ} (hv : Continuous v) (hvs : HasCompactSupport v)
    (hg : Continuous g) (hgs : HasCompactSupport g) (hvg : ∀ q, v q ≤ g q)
    {c : ℝ} (hc : 0 < c)
    (hocc : ∀ a b : ℝ≥0, a ≤ b → c * (∫ w, occupation g a b w ∂ν) ≤ 1)
    (s : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ t ≥ s, (∫ w, v (w t) ∂ν) < ε := by
  by_contra! h
  obtain ⟨n, hn⟩ := exists_nat_gt ((s : ℝ) + 1 / (c * ε))
  let t : ℝ≥0 := n
  have hct : (s : ℝ) + 1 / (c * ε) < t := by simpa [t] using hn
  have hst : (s : ℝ) ≤ t := (le_add_of_nonneg_right (by positivity)).trans hct.le
  have hbig : 1 < ((t : ℝ) - s) * (c * ε) :=
    (div_lt_iff₀ (by positivity : 0 < c * ε)).mp (by linarith)
  have hi := obs_int ν hg hgs s t
  have hlow : (∫ _ in Ioc (s : ℝ) t, ε) ≤
      ∫ r in Ioc (s : ℝ) t, ∫ w, g (w r.toNNReal) ∂ν := by
    refine setIntegral_mono_on (integrable_const _) hi.integral_prod_right measurableSet_Ioc ?_
    intro r hr
    have hsr : s ≤ r.toNNReal := by simpa using Real.toNNReal_mono hr.1.le
    exact (h _ hsr).trans (integral_mono (eval_int ν hv (hvs.exists_bound_of_continuous hv) _)
      (eval_int ν hg (hgs.exists_bound_of_continuous hg) _) (fun _ => hvg _))
  have he : (∫ w, occupation g s t w ∂ν) =
      ∫ r in Ioc (s : ℝ) t, ∫ w, g (w r.toNNReal) ∂ν := by
    unfold occupation
    simp_rw [intervalIntegral.integral_of_le hst]
    exact integral_integral_swap (f := fun (w : Ω) (r : ℝ) => g (w r.toNNReal)) hi
  rw [← he, setIntegral_const, Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr hst),
    smul_eq_mul] at hlow
  have hle := (mul_le_mul_of_nonneg_left hlow hc.le).trans (hocc s t hst)
  exact hbig.not_ge (by convert hle using 1; ring)

/-- A filled disk supplies both supermartingale bounds for arbitrary compact
sets and every law satisfying the native martingale problem. -/
theorem barrier_of_disk [IsCancelSMul Γ ℍ]
    (B : NativeBrownianLaw Γ) (o : Q) {K : Set Q} (hK : IsCompact K)
    (hDisk : Nonempty (CuspDiskFamily.FilledPoint Γ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ WP.V5.Local.unitDisc)) :
    Nonempty (Barrier (B.paths o) K) := by
  have := B.isProbability o
  obtain ⟨v, hv, hvs, hvd, hv01, hk⟩ := brownian_compact_test Γ K hK
  let L := nativeBrownianGenerator Γ v hvd
  have hL : Continuous L := nativeBrownianGenerator_continuous Γ v hvd
  have hLs : HasCompactSupport L := brownian_generator_support Γ v hvd hvs
  let g := v + |L|
  have hg : Continuous g := hv.add hL.abs
  have hgs : HasCompactSupport g := hvs.add hLs.abs
  have hvg (q : Q) : v q ≤ g q := le_add_of_nonneg_right (abs_nonneg (L q))
  have h0 (q : Q) : 0 ≤ g q := (hv01 q).1.trans (hvg q)
  obtain ⟨F, c, hF, hF01, hc, hf, hd⟩ := brownian_disc_drift Γ hDisk g hg hgs
  have hbound {a b : ℝ≥0} (hab : a ≤ b) {U : Set Ω}
      (hu : MeasurableSet[nativeBrownianFiltration Γ a] U) :=
    expected_drift B o hab hu hF hF01 hf hg hgs h0 hc.le hd
  refine ⟨⟨F, v, c, hc, hF, hv, hF01, hv01, fun q hq => (hk q hq).self_of_nhds,
    ?_, ?_, ?_⟩⟩
  · intro a b hab U hu
    exact (le_add_of_nonneg_right (mul_nonneg hc.le
      (integral_nonneg (occ_nonneg h0 hab)))).trans (hbound hab hu)
  · intro a b hab U hu
    have he : (∫ w in U, v (w b) ∂B.paths o) - (∫ w in U, v (w a) ∂B.paths o) =
        ∫ w in U, occupation L a b w ∂B.paths o := dynkin B o v hv hvs hvd hab hu
    have hi := occ_int (B.paths o) hL hLs hab
    have hj := occ_int (B.paths o) hg hgs hab
    have hle : (∫ w in U, -occupation L a b w ∂B.paths o) ≤
        ∫ w in U, occupation g a b w ∂B.paths o := by
      refine integral_mono hi.neg.integrableOn hj.integrableOn ?_
      intro w
      change -occupation L a b w ≤ occupation g a b w
      unfold occupation
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_mono_on (show (a : ℝ) ≤ b from hab)
        (occ_interval hL _ _ w).neg (occ_interval hg _ _ w)
        (fun _ _ => (neg_le_abs _).trans (le_add_of_nonneg_left (hv01 _).1))
    rw [integral_neg, ← he] at hle
    linear_combination hbound hab hu + mul_le_mul_of_nonneg_left hle hc.le
  · apply small_terminal (B.paths o) hv hvs hg hgs hvg hc
    intro a b hab
    have hi := hbound hab (U := univ) MeasurableSet.univ
    simp only [setIntegral_univ] at hi
    have hf0 : 0 ≤ ∫ w, F (w b) ∂B.paths o := integral_nonneg fun _ => (hF01 _).1
    have hf1 : (∫ w, F (w a) ∂B.paths o) ≤ ∫ _ : Ω, (1 : ℝ) ∂B.paths o := by
      have hb : ∃ C, ∀ q, ‖F q‖ ≤ C :=
        ⟨1, fun q => by rw [Real.norm_eq_abs, abs_of_nonneg (hF01 q).1]; exact (hF01 q).2⟩
      exact integral_mono (eval_int (B.paths o) hF hb a) (integrable_const _) (fun _ => (hF01 _).2)
    rw [integral_const, probReal_univ, one_smul] at hf1
    linarith

end BrownianEstimates
end WP.V5.Local.ConformalWitness.AnchoredHull
