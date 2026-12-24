import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinChild

/-! Actual FN orbital integration with a normalized child observable. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

variable (P : PsiTheory)

open WP.External Cutting WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Filter MeasureTheory Set
open scoped _root_.Topology

variable {g n : ℕ}
local notation "V" => WP.boundaryVolumeModel topologicalPsiTheory
open Leading Leading.Fixed Leading.Fixed.Trinion WP.V5.BoundaryRelabelProposal
open WP.V5.Local WP.V5.Local.FN
open scoped ENNReal

namespace Sweep

variable (hg : 3 ≤ g) (T : List ℝ) (hT : Nonneg T)

theorem one_orbit {r : ℝ} (hr : 0 < r) (f : ℝ → ℝ) (hf : Continuous f)
    (hp : ∀ x ∈ Ioo 0 r, 0 ≤ f x) :
    (orbital hg T hT (relativeMass g T r f)).toReal =
      ∫ x in (0 : ℝ)..r, x * f x := by
  let a := fun x => ENNReal.ofReal (x * f x)
  have ha : (Leading.ray).restrict (Ioo 0 r) = volume.restrict (Ioo 0 r) :=
    Measure.restrict_restrict_of_subset Ioo_subset_Ioi_self
  have hm : Measurable a := (measurable_id.mul hf.measurable).ennreal_ofReal
  have he : orbital hg T hT (relativeMass g T r f) = ∫⁻ x in Ioo 0 r, a x ∂Leading.ray := by
    rw [unfold_orbital _ _ _ _ (relativeMass_meas _ _ _ hf.measurable),
      ← lintegral_indicator measurableSet_Ioo]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ Ioo 0 r
    · obtain ⟨h₁,h₂⟩ := child_mass hg T hT hx.1.le
      rw [relativeMass,indicator_of_mem hx,indicator_of_mem hx,h₂,← mul_assoc,
        ← ENNReal.ofReal_mul (div_nonneg (hp x hx) h₁.le),div_mul_cancel₀ _ h₁.ne',mul_comm]
      exact (ENNReal.ofReal_mul hx.1.le).symm
    simp [relativeMass,hx]
  have hf' : ∀ᵐ x ∂volume.restrict (Ioo 0 r), a x < ⊤ :=
    ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)
  rw [he,ha,← integral_toReal hm.aemeasurable hf',intervalIntegral.integral_of_le hr.le,
    integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  exact ENNReal.toReal_ofReal (mul_nonneg hx.1.le (hp x hx))

end Sweep

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
