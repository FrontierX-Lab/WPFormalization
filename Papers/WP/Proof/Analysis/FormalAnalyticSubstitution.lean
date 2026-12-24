import Papers.WP.Proof.Analysis.FormalAnalyticTaylor
import Papers.WP.Proof.Analysis.FormalAnalyticBridge
import Mathlib.RingTheory.MvPowerSeries.Trunc

/-!
# Exact analytic realization of finite formal substitution

The coefficient of degree n in analytic composition only depends on the
outer coefficients of degree at most n. Truncating at total degree n+1 reduces
the identification to polynomial evaluation, whose ordinary Taylor series
agrees exactly with the project's finite `substitutionCoeff`.
-/

noncomputable section
namespace WP.Analysis
open scoped BigOperators Topology NNReal ENNReal
set_option maxHeartbeats 1200000

theorem polynomial_coeff_summable {m : ℕ} (P : MvPolynomial (Option (Fin m)) ℝ) (r : ℝ) :
    Summable (fun α => |MvPowerSeries.coeff α (P : MvPowerSeries (Option (Fin m)) ℝ)| * r ^ multiDegree α) := by
  apply summable_of_ne_finset_zero (s := P.support)
  intro α hα
  simp [MvPolynomial.coeff_coe, MvPolynomial.notMem_support_iff.mp hα]

theorem formalMultilinearOfMv_sum_polynomial {m : ℕ}
    (P : MvPolynomial (Option (Fin m)) ℝ) (x : Option (Fin m) → ℝ) :
    (formalMultilinearOfMv (P : MvPowerSeries (Option (Fin m)) ℝ)).sum x = MvPolynomial.eval x P := by
  classical
  have hs : HasSum (fun α => P.coeff α * ∏ s, x s ^ α s) (MvPolynomial.eval x P) := by
    rw [MvPolynomial.eval_eq']
    exact hasSum_sum_of_ne_finset_zero (fun α hα => by
      rw [MvPolynomial.notMem_support_iff.mp hα, zero_mul])
  have hf := hs.tsum_fiberwise multiDegree
  have heq (n : ℕ) :
      (∑' α : multiDegree ⁻¹' {n}, P.coeff α.val * ∏ s, x s ^ α.val s) =
        formalMultilinearOfMv (P : MvPowerSeries (Option (Fin m)) ℝ) n (fun _ => x) := by
    have hset : multiDegree ⁻¹' {n} = (degreeIndices m n : Set (Option (Fin m) →₀ ℕ)) := by
      ext α
      simp
    rw [hset]
    change (∑' α : degreeIndices m n, P.coeff α.val * ∏ s, x s ^ α.val s) = _
    calc
      _ = ∑ α ∈ degreeIndices m n, P.coeff α * ∏ s, x s ^ α s :=
        Finset.tsum_subtype (degreeIndices m n) (fun α => P.coeff α * ∏ s, x s ^ α s)
      _ = _ := by simp only [formalMultilinearOfMv_diagonal, MvPolynomial.coeff_coe]
  simpa only [heq, FormalMultilinearSeries.sum] using hf.tsum_eq

theorem formalMultilinearOfMv_polynomial_hasFPowerSeriesAt {m : ℕ}
    (P : MvPolynomial (Option (Fin m)) ℝ) :
    HasFPowerSeriesAt (fun x => MvPolynomial.eval x P)
      (formalMultilinearOfMv (P : MvPowerSeries (Option (Fin m)) ℝ)) 0 := by
  have h := formalMultilinearOfMv_hasFPowerSeriesAt (P : MvPowerSeries (Option (Fin m)) ℝ) 1
    (by norm_num) (polynomial_coeff_summable P 1)
  simpa only [funext (formalMultilinearOfMv_sum_polynomial P)] using h

theorem formalMultilinearOfMv_congr_degree {m n : ℕ}
    {Φ Ψ : MvPowerSeries (Option (Fin m)) ℝ}
    (h : ∀ α, multiDegree α = n → MvPowerSeries.coeff α Φ = MvPowerSeries.coeff α Ψ) :
    formalMultilinearOfMv Φ n = formalMultilinearOfMv Ψ n := by
  apply Finset.sum_congr rfl
  intro α hα
  rw [h α.val ((mem_degreeIndices α.val).mp α.property)]

theorem formalMultilinearOfMv_truncTotal {m n k : ℕ}
    (Φ : MvPowerSeries (Option (Fin m)) ℝ) (hk : k < n) :
    formalMultilinearOfMv ((MvPowerSeries.truncTotal n Φ : MvPolynomial _ ℝ) : MvPowerSeries (Option (Fin m)) ℝ) k =
      formalMultilinearOfMv Φ k := by
  apply formalMultilinearOfMv_congr_degree
  intro α hα
  rw [MvPolynomial.coeff_coe, MvPowerSeries.coeff_truncTotal]
  change multiDegree α < n
  omega

theorem formalMultilinearSeries_comp_congr_outer {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {q q' : FormalMultilinearSeries ℝ F G} (p : FormalMultilinearSeries ℝ E F)
    (n : ℕ) (hq : ∀ k ≤ n, q k = q' k) : (q.comp p) n = (q'.comp p) n := by
  ext v
  simp only [FormalMultilinearSeries.comp, sum_apply,
    FormalMultilinearSeries.compAlongComposition_apply]
  apply Finset.sum_congr rfl
  intro c hc
  rw [hq c.length c.length_le]


theorem substitutionCoeff_congr_input {m : ℕ}
    {Φ Ψ : MvPowerSeries (Option (Fin m)) ℝ}
    (U : Fin m → PowerSeries ℝ) (n : ℕ)
    (h : ∀ α, multiDegree α ≤ n → MvPowerSeries.coeff α Φ = MvPowerSeries.coeff α Ψ) :
    substitutionCoeff Φ U n = substitutionCoeff Ψ U n := by
  unfold substitutionCoeff
  apply Finset.sum_congr rfl
  intro α hα
  split_ifs with hd
  · rw [h _ (by rw [WP.Majorant.multiDegree_eq_sum]; exact hd)]
  · rfl

theorem substitutionCoeff_truncTotal {m : ℕ}
    (Φ : MvPowerSeries (Option (Fin m)) ℝ) (U : Fin m → PowerSeries ℝ) (n : ℕ) :
    substitutionCoeff ((MvPowerSeries.truncTotal (n + 1) Φ : MvPolynomial _ ℝ) :
      MvPowerSeries (Option (Fin m)) ℝ) U n = substitutionCoeff Φ U n := by
  apply substitutionCoeff_congr_input
  intro α hα
  rw [MvPolynomial.coeff_coe, MvPowerSeries.coeff_truncTotal]
  change multiDegree α < n + 1
  omega

theorem scalarTaylor_comp_truncTotal {m : ℕ}
    (Φ : MvPowerSeries (Option (Fin m)) ℝ)
    (r : ℝ) (hr : 0 < r)
    (hΦ : Summable (fun α => |MvPowerSeries.coeff α Φ| * r ^ multiDegree α))
    (z : ℝ → Option (Fin m) → ℝ) (hz : AnalyticAt ℝ z 0) (hz0 : z 0 = 0) (n : ℕ) :
    PowerSeries.coeff n (scalarTaylor (fun t => (formalMultilinearOfMv Φ).sum (z t))) =
      PowerSeries.coeff n (scalarTaylor (fun t =>
        MvPolynomial.eval (z t) (MvPowerSeries.truncTotal (n + 1) Φ))) := by
  obtain ⟨p, hp⟩ := hz
  have hΦ' := formalMultilinearOfMv_hasFPowerSeriesAt Φ r hr hΦ
  rw [← hz0] at hΦ'
  have hP := formalMultilinearOfMv_polynomial_hasFPowerSeriesAt
    (MvPowerSeries.truncTotal (n + 1) Φ)
  rw [← hz0] at hP
  rw [scalarTaylor_coeff_of_hasFPowerSeries
    (f := fun t => (formalMultilinearOfMv Φ).sum (z t)) (hΦ'.comp hp),
    scalarTaylor_coeff_of_hasFPowerSeries
    (f := fun t => MvPolynomial.eval (z t) (MvPowerSeries.truncTotal (n + 1) Φ)) (hP.comp hp)]
  unfold FormalMultilinearSeries.coeff
  rw [formalMultilinearSeries_comp_congr_outer p n (q' := formalMultilinearOfMv
    ((MvPowerSeries.truncTotal (n + 1) Φ : MvPolynomial _ ℝ) :
      MvPowerSeries (Option (Fin m)) ℝ)) (fun k hk =>
        (formalMultilinearOfMv_truncTotal Φ (by omega)).symm)]

theorem scalarTaylor_substitutionCoeff {m : ℕ}
    (Φ : MvPowerSeries (Option (Fin m)) ℝ)
    (r : ℝ) (hr : 0 < r)
    (hΦ : Summable (fun α => |MvPowerSeries.coeff α Φ| * r ^ multiDegree α))
    (z : ℝ → Option (Fin m) → ℝ) (hz : AnalyticAt ℝ z 0) (hz0 : z 0 = 0)
    (ht : ∀ᶠ t in nhds 0, z t none = t) (n : ℕ) :
    PowerSeries.coeff n (scalarTaylor (fun t => (formalMultilinearOfMv Φ).sum (z t))) =
      substitutionCoeff Φ (fun i => scalarTaylor (fun t => z t (some i))) n := by
  have hza (s : Option (Fin m)) : AnalyticAt ℝ (fun t => z t s) 0 :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Option (Fin m) => ℝ) s).analyticAt (z 0)).comp hz
  have hargs : (fun s => scalarTaylor (fun t => z t s)) =
      WP.Majorant.argumentSeries (fun i => scalarTaylor (fun t => z t (some i))) := by
    funext s
    cases s with
    | none => exact (scalarTaylor_congr ht).trans scalarTaylor_id
    | some i => rfl
  have hU0 (i : Fin m) : PowerSeries.coeff 0 (scalarTaylor (fun t => z t (some i))) = 0 := by
    simp [hz0]
  rw [scalarTaylor_comp_truncTotal Φ r hr hΦ z hz hz0 n,
    scalarTaylor_eval_mvPolynomial z hza, hargs,
    ← WP.Majorant.substitutionCoeff_polynomial _ _ hU0 n,
    substitutionCoeff_truncTotal]



end WP.Analysis
