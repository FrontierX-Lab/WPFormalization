import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneSimpleBranch

/-! Extract the signed logarithmic term directly from a numerator and denominator factorization. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter MeasureTheory Metric InnerProductSpace
open scoped Topology ContDiff Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

open WP.AlgebraicGeometry.MarkedCurves.Deligne
open WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

local notation "ground" => Spec (CommRingCat.of ℂ)

namespace FibreIntegral.Plane

variable {a z : ℂ} {c d : ℂ → ℂ} {w f m : ℂ → ℝ} {P S : ℝ} {positive : Bool}

def factored (positive : Bool) (a : ℂ) (c d : ℂ → ℂ) (z : ℂ) :=
  if positive then (z - a) * c z / d z else c z / ((z - a) * d z)

theorem factored_unit (positive : Bool) (hc : AnalyticAt ℂ c z) (hd : AnalyticAt ℂ d z)
    (hn : c z ≠ 0) (ht : d z ≠ 0) (hz : z - a ≠ 0) :
    AnalyticAt ℂ (factored positive a c d) z ∧ factored positive a c d z ≠ 0 := by
  have hh : AnalyticAt ℂ (fun y : ℂ => y - a) z := analyticAt_id.sub analyticAt_const
  cases positive
  · exact ⟨hc.div (hh.mul hd) (mul_ne_zero hz ht),div_ne_zero hn (mul_ne_zero hz ht)⟩
  exact ⟨(hh.mul hc).div hd ht,div_ne_zero (mul_ne_zero hz hn) ht⟩

theorem factored_log (positive : Bool)
    (hn : c z ≠ 0) (ht : d z ≠ 0) (hz : z - a ≠ 0) :
    Real.log (Complex.normSq (factored positive a c d z)) =
      Real.log (Complex.normSq (c z / d z)) +
        (if positive then Real.log (Complex.normSq (z - a))
          else -Real.log (Complex.normSq (z - a))) := by
  have h₁ := (Complex.normSq_pos.mpr (div_ne_zero hn ht)).ne'
  have h₂ := (Complex.normSq_pos.mpr hz).ne'
  cases positive
  · have he : factored false a c d z = c z / d z / (z - a) := by
      simp [factored,div_mul_eq_div_div,mul_comm]
    rw [he,Complex.normSq_div,Real.log_div h₁ h₂,sub_eq_add_neg]
    rfl
  have he : factored true a c d z = c z / d z * (z - a) := by
    simp only [factored,↓reduceIte]
    ring
  rw [he,map_mul,Real.log_mul h₁ h₂]
  rfl

theorem Branch.of_factored (hp : 0 < P) (hs : P < S)
    (hw : ∀ z ∈ closedBall a S, w =ᶠ[𝓝 z] 1)
    (hc : ∀ z ∈ tsupport w, AnalyticAt ℂ c z ∧ c z ≠ 0)
    (hd : ∀ z ∈ tsupport w, AnalyticAt ℂ d z ∧ d z ≠ 0)
    (hf : ∀ z ∈ tsupport w, P < ‖z - a‖ → ∀ᶠ y in 𝓝 z,
      f y = m y + Real.log (Complex.normSq (factored positive a c d y))) :
    Branch positive w m f a P S := by
  have hu (z) (hz : z ∈ closedBall a S) : z ∈ tsupport w := by
    apply subset_closure
    rw [Function.mem_support,show w z = 1 from (hw z hz).self_of_nhds]
    exact one_ne_zero
  have hn (z) (hz : P < ‖z - a‖) : z - a ≠ 0 := norm_pos_iff.mp (hp.trans hz)
  refine ⟨hp,hs,fun z hz => hw z (closedBall_subset_closedBall hs.le hz),?_,c / d,?_,?_⟩
  · intro z hz ht
    obtain ⟨h₁,h₂⟩ := factored_unit positive (hc z hz).1 (hd z hz).1
      (hc z hz).2 (hd z hz).2 (hn z ht)
    exact ⟨_,h₁,h₂,hf z hz ht⟩
  · intro z hz
    have hh := hu z hz
    exact ⟨(hc z hh).1.div (hd z hh).1 (hd z hh).2,div_ne_zero (hc z hh).2 (hd z hh).2⟩
  intro z hz ht
  have hh := hu z (ball_subset_closedBall hz)
  rw [(hf z hh ht).self_of_nhds,factored_log positive (hc z hh).2 (hd z hh).2
    (hn z ht),← add_assoc]
  rfl

end FibreIntegral.Plane

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
