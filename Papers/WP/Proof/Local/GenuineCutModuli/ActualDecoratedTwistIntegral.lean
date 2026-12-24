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

/-- Keep the physical twists and an arbitrary measurable observable on the decorated
parent. Its value need only be independent of the marking of that same parent. -/
theorem lintegral_decorated_physical_twists
    {r : ℕ} (x : PositiveLengths r)
    {K H Y Q : Type*} [Group K] [Countable K] [Group H] [Countable H]
    [MulAction K ((Fin r → ℝ) × Y)] [MulAction H Y]
    [MeasurableSpace Y] [MeasurableSpace Q]
    (μ : Measure Y) [SFinite μ] (ν : Measure Q) [SFinite ν] (π : Y → Q) (σ : Q → Y)
    (hπ : Measurable π) (hσ : Measurable σ) (hRight : Function.RightInverse σ π)
    (hOrbit : ∀ y z, π y = π z ↔ ∃ h : H, h • y = z)
    (hPres : ∀ h : H, MeasurePreserving (fun y : Y => h • y) μ μ)
    (C : MeasuredOrbitCharts H μ π ν)
    (e : H × (Fin r → ℤ) ≃ K) (shift : H → Y → Fin r → ℝ)
    (hAct : ∀ h n t y, e (h,n) • (t,y) =
      (shift h y + physicalTwistPeriodVector x n + t,h • y))
    (w : ((Fin r → ℝ) × Y) → ℝ≥0∞) (hw : Measurable w)
    (hWeight : ∀ p, (∑' k : K, w (k • p)) = 1)
    (f : ((Fin r → ℝ) × Y) → ℝ≥0∞) (hf : Measurable f)
    (hi : ∀ (k : K) p, f (k • p) = f p) :
    (∫⁻ p, f p * w p ∂volume.prod μ) =
      ∫⁻ t in physicalTwistBox x, ∫⁻ q, f (t,σ q) ∂ν := by
  let g (p : (Fin r → ℝ) × Y) := f p * w p
  have hg : Measurable g := hf.mul hw
  let J (y : Y) := ∫⁻ t : Fin r → ℝ, g (t,y) ∂volume
  have hJ : Measurable J := hg.lintegral_prod_left'
  change (∫⁻ p, g p ∂volume.prod μ) = _
  rw [lintegral_prod_symm' _ hg]
  change (∫⁻ y, J y ∂μ) = _
  rw [← measuredOrbitCharts_lintegral_group_sum μ ν π σ hπ hσ hRight hOrbit hPres C J hJ]
  have hB : Measurable (fun p : (Fin r → ℝ) × Q => f (p.1,σ p.2)) :=
    hf.comp (measurable_fst.prodMk (hσ.comp measurable_snd))
  rw [lintegral_lintegral_swap (μ := volume.restrict (physicalTwistBox x)) (ν := ν)
    (f := fun t q => f (t,σ q)) hB.aemeasurable]
  apply lintegral_congr
  intro q
  let F (h : H) (t : Fin r → ℝ) := ∑' n : Fin r → ℤ,
    g (shift h (σ q) + physicalTwistPeriodVector x n + t,h • σ q)
  have hM (h : H) : Measurable (F h) :=
    Measurable.tsum fun n => hg.comp
      ((measurable_const.add measurable_id).prodMk measurable_const)
  have hInt (h : H) : J (h • σ q) = ∫⁻ t in physicalTwistBox x, F h t ∂volume :=
    (lintegral_physicalTwistBox_periodic_sum x (shift h (σ q))
      (fun t => g (t,h • σ q)) (hg.comp measurable_prodMk_right)).symm
  simp_rw [hInt]
  rw [← lintegral_tsum (fun h => (hM h).aemeasurable)]
  have hPoint (t : Fin r → ℝ) : (∑' h : H, F h t) = f (t,σ q) := by
    have he : (∑' k : K, g (k • (t,σ q))) = f (t,σ q) := by
      simp only [g,hi,ENNReal.tsum_mul_left,hWeight,mul_one]
    rw [← e.tsum_eq (fun k : K => g (k • (t,σ q))),ENNReal.tsum_prod'] at he
    simp_rw [hAct] at he
    exact he
  simp_rw [hPoint]

end WP.V5.GenuineChildCut
