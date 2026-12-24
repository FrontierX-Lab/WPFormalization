module

public import Papers.WP.Proof.Analysis.PlanarRegularity.DbarConvolution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.Constructions

/-! Local smoothness for the real Laplacian with a smooth potential. -/

@[expose] public noncomputable section
set_option autoImplicit false
open Complex Function Metric Set
open scoped Topology ContDiff ComplexConjugate

namespace WP.Analysis.PlanarRegularity

private theorem local_compact_extension {f : ℂ → ℂ} {U : Set ℂ} {k : ℕ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ k f U) (x : ℂ) (hx : x ∈ U) :
    ∃ r > 0, ball x r ⊆ U ∧ ∃ g : ℂ → ℂ,
      ContDiff ℝ k g ∧ HasCompactSupport g ∧ EqOn g f (ball x r) := by
  obtain ⟨R, hR, hRU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  let r := R / 4
  have hr : 0 < r := by positivity
  let β : ContDiffBump x := ⟨r, R / 2, hr, by dsimp only [r]; linarith⟩
  let g (z : ℂ) := β z • f z
  have hts : tsupport (fun z => β z) ⊆ U := by
    rw [β.tsupport_eq]
    exact fun z hz => hRU (mem_ball.mpr ((mem_closedBall.mp hz).trans_lt (half_lt_self hR)))
  have hG : ContDiff ℝ k g := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ tsupport (fun z => β z)
    · exact β.contDiff.contDiffAt.smul
        ((hf z (hts hz)).contDiffAt (hU.mem_nhds (hts hz)))
    · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport (f := fun z => β z)).isOpen_compl.mem_nhds hz] with w hw
      have hβ := image_eq_zero_of_notMem_tsupport (f := fun p => β p) hw
      simp [g, hβ]
  have hgc : HasCompactSupport g := β.hasCompactSupport.smul_right
  refine ⟨r, hr, ball_subset_ball (show r ≤ R by dsimp only [r]; linarith) |>.trans hRU,
    g, hG, hgc, ?_⟩
  intro z hz
  simp only [g, β.one_of_mem_closedBall (ball_subset_closedBall hz), one_smul]

private theorem contDiffOn_of_dbar {w f : ℂ → ℂ} {U : Set ℂ} {k : ℕ}
    (hk : 1 ≤ k) (hU : IsOpen U) (hw : DifferentiableOn ℝ w U)
    (hf : ContDiffOn ℝ k f U) (he : EqOn (dbar w) f U) :
    ContDiffOn ℝ k w U := by
  intro x hx
  obtain ⟨r, hr, hsub, g, hg, hgc, hagree⟩ := local_compact_extension hU hf x hx
  obtain ⟨v, hv, hev⟩ := exists_dbar_eq hk hg hgc
  let hol (z : ℂ) := w z - v z
  have hk₀ : k ≠ 0 := (lt_of_lt_of_le Nat.zero_lt_one hk).ne'
  have hvD : Differentiable ℝ v := hv.differentiable (by exact_mod_cast hk₀)
  have hhol : DifferentiableOn ℂ hol (ball x r) := by
    intro z hz
    have hwD := (hw z (hsub hz)).differentiableAt (hU.mem_nhds (hsub hz))
    apply (differentiableAt_of_dbar_eq_zero (hwD.sub (hvD z)) ?_).differentiableWithinAt
    have hcalc : dbar hol z = dbar w z - dbar v z := by
      simp only [dbar, hol, fderiv_fun_sub hwD (hvD z), sub_apply]
      ring
    change dbar hol z = 0
    rw [hcalc, he (hsub hz), hev, hagree hz, sub_self]
  have holAt : ContDiffAt ℝ k hol x := ((hhol.analyticOnNhd isOpen_ball x (mem_ball_self hr)).restrictScalars
    (𝕜 := ℝ)).contDiffAt
  exact ((holAt.add hv.contDiffAt).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z => (sub_add_cancel (w z) (v z)).symm)).contDiffWithinAt

private theorem dbar_conj {u : ℂ → ℂ} {z : ℂ} (hu : DifferentiableAt ℝ u z) :
    dbar (conj ∘ u) z = conj (dz u z) := by
  have hc : HasFDerivAt (conj ∘ u) ((conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ u z)) z :=
    (conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp _ hu.hasFDerivAt
  have hconj (a : ℂ) : (conjCLE : ℂ →L[ℝ] ℂ) a = conj a := conjCLE_apply a
  simp only [dbar, dz, hc.fderiv, ContinuousLinearMap.comp_apply, hconj,
    map_sub, map_mul, conj_I, neg_mul, sub_neg_eq_add]

private theorem contDiffOn_of_dz {w f : ℂ → ℂ} {U : Set ℂ} {k : ℕ}
    (hk : 1 ≤ k) (hU : IsOpen U) (hw : DifferentiableOn ℝ w U)
    (hf : ContDiffOn ℝ k f U) (he : EqOn (dz w) f U) :
    ContDiffOn ℝ k w U := by
  have hc : ContDiff ℝ k (conj : ℂ → ℂ) := conjCLE.contDiff
  have hk₀ : k ≠ 0 := (lt_of_lt_of_le Nat.zero_lt_one hk).ne'
  have hConjDiff : DifferentiableOn ℝ (conj ∘ w) U :=
    (hc.differentiable (by exact_mod_cast hk₀)).differentiableOn.comp hw (mapsTo_univ _ _)
  have hConjEq : EqOn (dbar (conj ∘ w)) (conj ∘ f) U := by
    intro z hz
    change dbar (conj ∘ w) z = conj (f z)
    rw [dbar_conj ((hw z hz).differentiableAt (hU.mem_nhds hz)), he hz]
  have h := contDiffOn_of_dbar hk hU hConjDiff (hc.comp_contDiffOn hf) hConjEq
  exact (hc.comp_contDiffOn h).congr fun z _ => by simp [Function.comp_apply]

/-- Local regularity for the equation `Δu = V u` with the actual Euclidean
Laplacian in the original complex coordinate. -/
theorem smooth_of_laplacian_eq_mul {u V : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hu : ContDiffOn ℝ 2 u U) (hV : ContDiffOn ℝ ∞ V U)
    (he : EqOn (Laplacian.laplacian u) (V * u) U) : ContDiffOn ℝ ∞ u U := by
  have advance (k : ℕ) (hk : 2 ≤ k) (huK : ContDiffOn ℝ k u U) :
      ContDiffOn ℝ (k + 1 : ℕ) u U := by
    have hvu : ContDiffOn ℝ k (V * u) U := (hV.of_le (by simp)).mul huK
    have hdz : DifferentiableOn ℝ (dz u) U :=
      (contDiffOn_dz (k := 1) hU hu).differentiableOn one_ne_zero
    have hdb : DifferentiableOn ℝ (dbar u) U :=
      (contDiffOn_dbar (k := 1) hU hu).differentiableOn one_ne_zero
    have h1 : 1 ≤ k := le_trans (by decide) hk
    have hdzK := contDiffOn_of_dbar h1 hU hdz hvu (fun z hz =>
      (dbar_dz_eq_laplacian ((hu z hz).contDiffAt (hU.mem_nhds hz))).1.trans (he hz))
    have hdbK := contDiffOn_of_dz h1 hU hdb hvu (fun z hz =>
      (dbar_dz_eq_laplacian ((hu z hz).contDiffAt (hU.mem_nhds hz))).2.trans (he hz))
    exact contDiffOn_succ_of_dbar_dz hU (hu.differentiableOn (by norm_num)) hdbK hdzK
  rw [contDiffOn_infty]
  intro n
  induction n with
  | zero => exact hu.of_le (by norm_num)
  | succ n ih =>
    by_cases hn : 2 ≤ n
    · exact advance n hn ih
    · exact hu.of_le (by exact_mod_cast (show n + 1 ≤ 2 by omega))

end WP.Analysis.PlanarRegularity
