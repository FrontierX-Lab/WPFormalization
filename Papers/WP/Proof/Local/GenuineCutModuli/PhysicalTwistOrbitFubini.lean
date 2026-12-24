import Papers.WP.Proof.Local.GenuineCutModuli.MeasuredGroupOrbitUnfolding
import Papers.WP.Proof.Local.GenuineCutModuli.PhysicalTwistLattice

/-! The fixed-length quotient integral follows from full child orbifold
charts and the literal lattice of physical twist periods. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false

open Set MeasureTheory
open scoped ENNReal

namespace WP.V5.GenuineChildCut

open WP.V5.BoundaryRelabelProposal

/-- A measurable normalized marking weight leaves the original physical
box volume times the full child orbifold integral. The parent lift may
shift the origin in each child's twist fibre. -/
theorem lintegral_physical_twist_and_child_orbits
    {r : ℕ} (x : PositiveLengths r)
    {K H Y Q : Type*} [Group K] [Countable K] [Group H] [Countable H]
    [MulAction K ((Fin r → ℝ) × Y)] [MulAction H Y]
    [MeasurableSpace Y] [MeasurableSpace Q]
    (μ : Measure Y) [SFinite μ] (ν : Measure Q) (π : Y → Q) (σ : Q → Y)
    (hπ : Measurable π) (hσ : Measurable σ) (hRight : Function.RightInverse σ π)
    (hOrbit : ∀ y z, π y = π z ↔ ∃ h : H, h • y = z)
    (hPres : ∀ h : H, MeasurePreserving (fun y : Y => h • y) μ μ)
    (C : MeasuredOrbitCharts H μ π ν)
    (e : H × (Fin r → ℤ) ≃ K) (shift : H → Y → Fin r → ℝ)
    (hAct : ∀ h n t y, e (h,n) • (t,y) =
      (shift h y + physicalTwistPeriodVector x n + t,h • y))
    (w : ((Fin r → ℝ) × Y) → ℝ≥0∞) (hw : Measurable w)
    (hWeight : ∀ p, (∑' k : K, w (k • p)) = 1)
    (f : Q → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ p, f (π p.2) * w p ∂volume.prod μ) =
      (∫⁻ q, f q ∂ν) * volume (physicalTwistBox x) := by
  let J (y : Y) := ∫⁻ t : Fin r → ℝ, w (t,y) ∂volume
  have hJ : Measurable J := hw.lintegral_prod_left'
  have hProd : Measurable (fun p : (Fin r → ℝ) × Y => f (π p.2) * w p) :=
    (hf.comp (hπ.comp measurable_snd)).mul hw
  rw [lintegral_prod_symm' _ hProd]
  have hInner (y : Y) : (∫⁻ t : Fin r → ℝ, f (π y) * w (t,y) ∂volume) =
      f (π y) * J y := lintegral_const_mul _ (hw.comp measurable_prodMk_right)
  simp_rw [hInner]
  rw [← measuredOrbitCharts_lintegral_group_sum μ ν π σ hπ hσ hRight hOrbit hPres C
    (fun y => f (π y) * J y) ((hf.comp hπ).mul hJ)]
  rw [← lintegral_mul_const _ hf]
  apply lintegral_congr
  intro q
  have hF (h : H) : π (h • σ q) = q :=
    (((hOrbit (σ q) (h • σ q)).mpr ⟨h,rfl⟩).symm).trans (hRight q)
  simp_rw [hF,ENNReal.tsum_mul_left]
  congr 1
  let F (h : H) (t : Fin r → ℝ) := ∑' n : Fin r → ℤ,
    w (shift h (σ q) + physicalTwistPeriodVector x n + t,h • σ q)
  have hM (h : H) : Measurable (F h) :=
    Measurable.tsum fun n => hw.comp
      ((measurable_const.add measurable_id).prodMk measurable_const)
  have hInt (h : H) : J (h • σ q) = ∫⁻ t in physicalTwistBox x, F h t ∂volume :=
    (lintegral_physicalTwistBox_periodic_sum x (shift h (σ q))
      (fun t => w (t,h • σ q)) (hw.comp measurable_prodMk_right)).symm
  simp_rw [hInt]
  rw [← lintegral_tsum (fun h => (hM h).aemeasurable)]
  have hPoint (t : Fin r → ℝ) : (∑' h : H, F h t) = 1 := by
    rw [← hWeight (t,σ q), ← e.tsum_eq (fun k : K => w (k • (t,σ q))),ENNReal.tsum_prod']
    simp_rw [hAct]
    rfl
  simp_rw [hPoint,setLIntegral_one]

end WP.V5.GenuineChildCut
