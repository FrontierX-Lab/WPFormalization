import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingCutOrbit

/-! Only finiteness of the total quotient mass is needed to add the unfolded contributions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading

open WP.External MeasureTheory WP.V5.GenuineChildCut Filter
open scoped _root_.Topology
variable {g n : ℕ}
open Real
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.WPSource
open WP.V5.BoundaryRelabelProposal
open scoped ENNReal
open Function Set
namespace Fixed
variable {S : Fixed} {σ : S.Q → S.X} {b : ℝ} {f h : S.X → ℝ≥0∞} {x y : ℝ}

def Contribution (S : Fixed) (σ : S.Q → S.X) (b : ℝ) (f : S.X → ℝ≥0∞) (x : ℝ) :=
  Measurable (fun q => f (σ q)) ∧ ((∫⁻ q, f (σ q) ∂S.ν) ≠ ⊤ →
    b * (∫⁻ q, f (σ q) ∂S.ν).toReal = x)

theorem Contribution.add (hf : S.Contribution σ b f x) (hh : S.Contribution σ b h y) :
    S.Contribution σ b (fun z => f z + h z) (x + y) := by
  refine ⟨hf.1.add hh.1, fun hne => ?_⟩
  rw [lintegral_add_left hf.1, ENNReal.add_ne_top] at hne
  rw [lintegral_add_left hf.1, ENNReal.toReal_add hne.1 hne.2,
    mul_add, hf.2 hne.1, hh.2 hne.2]

theorem Contribution.half (hf : S.Contribution σ b f x) :
    S.Contribution σ b (fun z => (2 : ℝ≥0∞)⁻¹ * f z) (1 / 2 * x) := by
  refine ⟨measurable_const.mul hf.1, fun hne => ?_⟩
  rw [lintegral_const_mul _ hf.1] at hne
  have hfin : (∫⁻ q, f (σ q) ∂S.ν) ≠ ⊤ :=
    fun he => hne (ENNReal.mul_eq_top.mpr (.inl ⟨by simp, he⟩))
  rw [lintegral_const_mul _ hf.1, ENNReal.toReal_mul, ← hf.2 hfin]
  norm_num
  ring

theorem Contribution.sum {ι : Type} (I : Finset ι) (F : ι → S.X → ℝ≥0∞)
    (X : ι → ℝ) (hf : ∀ i ∈ I, S.Contribution σ b (F i) (X i)) :
    S.Contribution σ b (fun z => ∑ i ∈ I, F i z) (∑ i ∈ I, X i) := by
  have hm : ∀ i ∈ I, Measurable (fun q => F i (σ q)) := fun i hi => (hf i hi).1
  refine ⟨I.measurable_fun_sum hm, fun hne => ?_⟩
  rw [lintegral_finsetSum I hm, ENNReal.sum_ne_top] at hne
  rw [lintegral_finsetSum I hm, ENNReal.toReal_sum hne, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => (hf i hi).2 (hne i hi)

theorem Presented.contribution {E : Type} [MeasurableSpace E] {μ₀ : Measure E}
    {D : E → Description} {q : E → ℝ≥0∞} (A : S.Presented μ₀ D q f)
    (hq : Measurable q) (hσ : Measurable σ) (hr : RightInverse σ S.proj) (u : E → ℝ)
    (hu : ∀ᵐ t ∂μ₀, b * (q t * (D t).content).toReal = u t)
    (hi : Integrable u μ₀ → (∫ t, u t ∂μ₀) = x) : S.Contribution σ b f x := by
  obtain ⟨hm, hn, he⟩ := A.integral hq σ hσ hr
  refine ⟨hm, fun hne => ?_⟩
  rw [he] at hne
  rw [he, ← integral_toReal hn (ae_lt_top' hn hne), ← integral_const_mul, integral_congr_ae hu]
  exact hi (((integrable_toReal_of_lintegral_ne_top hn hne).const_mul b).congr hu)

end Fixed

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
