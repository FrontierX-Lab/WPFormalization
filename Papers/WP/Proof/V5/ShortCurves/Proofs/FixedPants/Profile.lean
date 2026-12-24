import Papers.WP.Proof.V5.ShortCurves.Definitions
import Papers.WP.Proof.RandomGeometry.PantsMoments
import Papers.WP.Proof.RandomGeometry.PantsFixedOrderAsymptotics
import Papers.WP.Proof.Volumes.BoundaryProof

/-! The source fixed-physical-length boundary mass on the actual compact
parameter interval. No desired statistical limit is part of its definition. -/

noncomputable section
namespace WP.V5.Stage1.FixedPants
open Set Filter MeasureTheory Task2.ShortCurves
open scoped Topology BigOperators

lemma boundaryFactor_length_continuous (Y : ℝ) (hY : Y ∈ Icc (0 : ℝ) y₀) :
    Continuous (boundaryFactor Y) := by
  let f : ℝ → (Icc (0 : ℝ) y₀) × ℝ := fun t => (⟨Y,hY⟩,t)
  have hf : Continuous f := continuous_const.prodMk continuous_id
  have h := boundaryFactor_joint_continuous.comp hf
  change Continuous (fun t : ℝ => boundaryFactor Y t) at h
  exact h

lemma pantsBoundaryMass_continuous (L : ℝ) :
    Continuous (fun Y : Icc (0 : ℝ) y₀ => pantsBoundaryMass Y L) := by
  have hc : Continuous (fun p : (Icc (0 : ℝ) y₀) × ℝ =>
      p.2*boundaryFactor p.1 p.2) := continuous_snd.mul boundaryFactor_joint_continuous
  have hi := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ:=volume) (f:=fun Y : Icc (0 : ℝ) y₀ => fun t : ℝ => t*boundaryFactor Y t) hc 0 L
  exact continuous_const.mul hi

lemma pantsBoundaryMass_lower (Y L : ℝ) (hY : Y ∈ Icc (0 : ℝ) y₀) (hL : 0 ≤ L) :
    L^2 ≤ pantsBoundaryMass Y L := by
  have hi := intervalIntegral.integral_mono_on (μ:=volume) hL
    (continuous_id.intervalIntegrable 0 L)
    ((continuous_id.mul (boundaryFactor_length_continuous Y hY)).intervalIntegrable 0 L)
    (fun t ht => le_mul_of_one_le_right ht.1 (one_le_boundaryFactor Y t))
  have hid : (∫ t : ℝ in (0)..L, t) = L^2/2 := by
    simpa only [zero_pow (by norm_num : (2:ℕ) ≠ 0),sub_zero] using integral_id (a:=(0:ℝ)) (b:=L)
  change (∫ t : ℝ in (0)..L, t) ≤ (∫ t : ℝ in (0)..L, t*boundaryFactor Y t) at hi
  rw [hid] at hi
  unfold pantsBoundaryMass
  linarith

lemma pantsBoundaryMass_pos (Y L : ℝ) (hY : Y ∈ Icc (0 : ℝ) y₀) (hL : 0 < L) :
    0 < pantsBoundaryMass Y L := (sq_pos_of_pos hL).trans_le (pantsBoundaryMass_lower Y L hY hL.le)

lemma pants_profile_box_integral (r : ℕ) (Y L : ℝ)
    (hL : 0 ≤ L) :
    (∫ x : Fin r → ℝ, ∏ i, (x i*boundaryFactor Y (x i))
      ∂(RandomGeometry.pantsBoxMeasure r L)) = (pantsBoundaryMass Y L/2)^r := by
  rw [RandomGeometry.pantsBoxMeasure, integral_fintype_prod_eq_pow (fun t : ℝ => t*boundaryFactor Y t)]
  simp only [Fintype.card_fin]
  congr 1
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL]
  unfold pantsBoundaryMass
  ring

end WP.V5.Stage1.FixedPants
