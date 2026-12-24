import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
/-! An actual saddle follows from positive bounded mean derivatives; it is
not a field or an additional hypothesis of the final source statement. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsModerateCentralProof
open Set

lemma interval_mean_chords (f:ℝ→ℝ) (a b c B:ℝ)
    (hd:∀x∈Icc a b,HasDerivAt f (deriv f x) x)
    (hlo:∀x∈Icc a b,c ≤ deriv f x) (hhi:∀x∈Icc a b,deriv f x ≤ B)
    (x:ℝ) (hx:x∈Icc a b) (y:ℝ) (hy:y∈Icc a b) (hxy:x ≤ y) :
    c*(y-x) ≤ f y-f x ∧ f y-f x ≤ B*(y-x) := by
  have hcont : ContinuousOn f (Icc a b) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (interior (Icc a b)) :=
    fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
  exact ⟨(convex_Icc a b).mul_sub_le_image_sub_of_le_deriv hcont hdiff
    (fun t ht => hlo t (interior_subset ht)) x hx y hy hxy,
    (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le hcont hdiff
    (fun t ht => hhi t (interior_subset ht)) x hx y hy hxy⟩

lemma uniform_mean_saddle (f:ℝ→ℝ) (c B q:ℝ) (hc:0 < c)
    (hd:∀x∈Icc (1/2:ℝ) 1,HasDerivAt f (deriv f x) x)
    (hlo:∀x∈Icc (1/2:ℝ) 1,c ≤ deriv f x)
    (hhi:∀x∈Icc (1/2:ℝ) 1,deriv f x ≤ B)
    (hqlo:f 1-c/4 ≤ q) (hqhi:q ≤ f 1) :
    ∃ρ∈Icc (1/2:ℝ) 1,f ρ=q ∧ c*(1-ρ) ≤ f 1-q ∧
      ∀x∈Icc ρ 1,0 ≤ f x-q ∧ f x-q ≤ B*(x-ρ) := by
  have ha : (1/2:ℝ)∈Icc (1/2:ℝ) 1 := by norm_num
  have hb : (1:ℝ)∈Icc (1/2:ℝ) 1 := by norm_num
  have hchord := interval_mean_chords f _ _ c B hd hlo hhi (1/2) ha 1 hb (by norm_num)
  have hq : q∈Icc (f (1/2)) (f 1) := ⟨by linarith,hqhi⟩
  obtain ⟨ρ,hρ,hEq⟩ := intermediate_value_Icc (by norm_num : (1/2:ℝ) ≤ 1)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt) hq
  refine ⟨ρ,hρ,hEq,?_,?_⟩
  · simpa only [hEq] using (interval_mean_chords f _ _ c B hd hlo hhi ρ hρ 1 hb hρ.2).1
  · intro x hx
    have hxfull : x∈Icc (1/2:ℝ) 1 := ⟨hρ.1.trans hx.1,hx.2⟩
    have hbnd := interval_mean_chords f _ _ c B hd hlo hhi ρ hρ x hxfull hx.1
    rw [hEq] at hbnd
    exact ⟨(mul_nonneg hc.le (sub_nonneg.mpr hx.1)).trans hbnd.1,hbnd.2⟩

end WP.V5.FoundationsModerateCentralProof
