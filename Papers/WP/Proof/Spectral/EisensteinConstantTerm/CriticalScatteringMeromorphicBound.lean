import Papers.WP.Proof.Spectral.EisensteinConstantTerm.MeromorphicLeadingVector
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! The original reflection identity removes poles of a meromorphic scattering
matrix once its literal initial symmetry and reality have been transported. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open Filter Set Matrix
open scoped _root_.Topology ComplexConjugate

private theorem critical_line_approaches_puncture (s : ℂ) :
    Tendsto (fun t : ℝ => s + (t : ℂ) * Complex.I) (𝓝[≠] 0) (𝓝[≠] s) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hc : Continuous (fun t : ℝ => s + (t : ℂ) * Complex.I) := by fun_prop
    simpa using hc.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ) (a := 0))
  · filter_upwards [self_mem_nhdsWithin] with t ht
    change s + (t : ℂ) * Complex.I ≠ s
    have ht' : t ≠ 0 := ht
    intro he
    have hc : (t : ℂ) * Complex.I = 0 := by linear_combination he
    exact ht' (Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hc).resolve_right Complex.I_ne_zero))

private theorem analytic_germ_of_bounded_on_critical_line {f : ℂ → ℂ} {s : ℂ}
    (hm : MeromorphicAt f s)
    (hb : ∀ᶠ t : ℝ in 𝓝[≠] 0, ‖f (s + (t : ℂ) * Complex.I)‖ ≤ 1) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g s ∧ f =ᶠ[𝓝[≠] s] g := by
  rcases meromorphicAt_original_analytic_or_leading hm with h | ⟨n,g,hn,hg,hne,hEq⟩
  · exact h
  exfalso
  have hT := critical_line_approaches_puncture s
  let z (t : ℝ) := s + (t : ℂ) * Complex.I
  have hZ : Tendsto z (𝓝[≠] 0) (𝓝 s) := hT.mono_right nhdsWithin_le_nhds
  have hNorm : Tendsto (fun t : ℝ => ‖g (z t)‖) (𝓝[≠] 0) (𝓝 ‖g s‖) :=
    (hg.continuousAt.norm.tendsto.comp hZ)
  have hUpper : Tendsto (fun t : ℝ => ‖z t - s‖ ^ n) (𝓝[≠] 0) (𝓝 0) := by
    have hc : Continuous (fun w : ℂ => ‖w - s‖ ^ n) := by fun_prop
    have h := (hc.continuousAt (x := s)).tendsto.comp hZ
    simpa only [Function.comp_def, sub_self, norm_zero, zero_pow hn.ne'] using h
  have hLe : ∀ᶠ t : ℝ in 𝓝[≠] 0, ‖g (z t)‖ ≤ ‖z t - s‖ ^ n := by
    filter_upwards [hT.eventually hEq, hb] with t he hbt
    change (z t - s) ^ n • f (z t) = g (z t) at he
    rw [← he, norm_smul, norm_pow]
    calc
      _ ≤ ‖z t - s‖ ^ n * 1 :=
        mul_le_mul_of_nonneg_left hbt (pow_nonneg (norm_nonneg _) n)
      _ = _ := mul_one _
  exact hne (norm_eq_zero.mp (le_antisymm (le_of_tendsto_of_tendsto hNorm hUpper hLe)
    (norm_nonneg _)))

private theorem norm_matrix_entry_le_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A * star A = 1) (i j : Fin n) :
    ‖A i j‖ ≤ 1 := by
  classical
  have hDiag := congrArg Complex.re (congrFun (congrFun hA i) i)
  change (∑ k, A i k * conj (A i k)).re = ((1 : Matrix (Fin n) (Fin n) ℂ) i i).re at hDiag
  have hTerm (k : Fin n) : (A i k * conj (A i k)).re = ‖A i k‖ ^ 2 := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  change Complex.reAddGroupHom (∑ k, A i k * conj (A i k)) = _ at hDiag
  rw [map_sum Complex.reAddGroupHom] at hDiag
  change (∑ k, (A i k * conj (A i k)).re) = _ at hDiag
  simp only [hTerm, Matrix.one_apply_eq, Complex.one_re] at hDiag
  have hsq : ‖A i j‖ ^ 2 ≤ 1 := by
    rw [← hDiag]
    exact Finset.single_le_sum (fun k _ => sq_nonneg ‖A i k‖) (Finset.mem_univ j)
  nlinarith [norm_nonneg (A i j)]

/-- Meromorphic reflection, symmetry and reality imply actual analytic
extension for every entry through the critical line. -/
theorem scattering_entries_analytic_germ_of_reflection {n : ℕ}
    (B : ℂ → Matrix (Fin n) (Fin n) ℂ)
    (hB : ∀ i j, Meromorphic (fun s => B s i j))
    (hReflect : ∀ s, (fun z => B z * B (1 - z)) =ᶠ[𝓝[≠] s] 1)
    (hSym : ∀ s, (fun z => (B z)ᵀ) =ᶠ[𝓝[≠] s] B)
    (hReal : ∀ s, (fun z => B (conj z)) =ᶠ[𝓝[≠] s] (fun z => (B z).map conj))
    (s : ℂ) (hs : s.re = 1 / 2) (i j : Fin n) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g s ∧ (fun z => B z i j) =ᶠ[𝓝[≠] s] g := by
  apply analytic_germ_of_bounded_on_critical_line (hB i j s)
  let z (t : ℝ) := s + (t : ℂ) * Complex.I
  have hT := critical_line_approaches_puncture s
  filter_upwards [hT.eventually (hReflect s), hT.eventually (hSym s),
    hT.eventually (hReal s)] with t hMul hS hR
  have hRef : 1 - z t = conj (z t) := by
    apply Complex.ext
    · norm_num [z, hs, Complex.add_re, Complex.mul_re, Complex.sub_re]
    · norm_num [z, Complex.add_im, Complex.mul_im, Complex.sub_im]
      ring
  have hStar : B (1 - z t) = star (B (z t)) := by
    rw [hRef]
    rw [hR]
    ext k l
    change conj (B (z t) k l) = conj (B (z t) l k)
    exact congrArg conj (congrFun (congrFun hS l) k)
  have hU : B (z t) * star (B (z t)) = 1 := by
    rw [← hStar]
    exact hMul
  exact norm_matrix_entry_le_one _ hU i j

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
