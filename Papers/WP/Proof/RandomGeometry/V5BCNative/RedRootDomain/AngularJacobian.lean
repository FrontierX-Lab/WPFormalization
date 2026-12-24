import Papers.WP.Proof.RandomGeometry.V5BCNative.RedRootDomain.DoubleCell

/-! Actual Lebesgue Jacobian of literal doubling on BOTH child-type
coordinates at every cubic. This is computed, not supplied by BC input. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.CyclicReroot
open WP.V5.Brownian.BC.Geometry Common VertexRoot

theorem doubleReal_volume : (volume : Measure ℝ).map (fun a => 2*a) = (1/2 : ℝ≥0∞) • volume := by
  simpa using Real.map_volume_mul_left (a := 2) (by norm_num)

theorem doublePair_volume : (volume : Measure (ℝ × ℝ)).map (fun ab => (2*ab.1,2*ab.2)) =
    (1/4 : ℝ≥0∞) • volume := by
  calc
    _ = ((volume : Measure ℝ).map (fun a => 2*a)).prod
      ((volume : Measure ℝ).map (fun a => 2*a)) :=
        (Measure.map_prod_map volume volume (by fun_prop) (by fun_prop)).symm
    _ = _ := by
      rw [doubleReal_volume,Measure.prod_smul_left,Measure.prod_smul_right,smul_smul]
      have hc : (2 : ℝ≥0∞)⁻¹*2⁻¹=4⁻¹ := by
        rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
        norm_num
      norm_num only [one_div]
      rw [hc]
      rfl

theorem pi_quarter_volume (s : Shape) :
    Measure.pi (fun _ : Fin s.numNodes => (1/4 : ℝ≥0∞) • (volume : Measure (ℝ × ℝ))) =
      (1/4 : ℝ≥0∞)^s.numNodes • angleVolume s := by
  haveI : SigmaFinite ((1/4 : ℝ≥0∞) • (volume : Measure (ℝ × ℝ))) := by
    rw [← withDensity_const]
    exact SigmaFinite.withDensity_of_ne_top' (fun _ => by norm_num)
  apply Measure.pi_eq
  intro A hA
  rw [Measure.smul_apply,angleVolume,Measure.pi_pi]
  simp only [smul_eq_mul,Measure.smul_apply,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem measurable_doubleCoordinates (s : Shape) : Measurable (doubleCoordinates s) := by
  apply measurable_pi_iff.mpr
  intro i
  exact ((measurable_const.mul (measurable_pi_apply i).fst).prodMk
    (measurable_const.mul (measurable_pi_apply i).snd))

theorem doubleCoordinates_volume (s : Shape) : (angleVolume s).map (doubleCoordinates s) =
    (1/4 : ℝ≥0∞)^s.numNodes • angleVolume s := by
  haveI : SigmaFinite ((1/4 : ℝ≥0∞) • (volume : Measure (ℝ × ℝ))) := by
    rw [← withDensity_const]
    exact SigmaFinite.withDensity_of_ne_top' (fun _ => by norm_num)
  let f : Fin s.numNodes → (ℝ × ℝ) → (ℝ × ℝ) := fun _ ab => (2*ab.1,2*ab.2)
  have hf : ∀ i, MeasurePreserving (f i) volume ((1/4 : ℝ≥0∞) • volume) :=
    fun _ => ⟨by fun_prop,doublePair_volume⟩
  exact (measurePreserving_pi (fun _ : Fin s.numNodes => (volume : Measure (ℝ × ℝ)))
    (fun _ => (1/4 : ℝ≥0∞) • volume) hf).map_eq.trans (pi_quarter_volume s)

end WP.V5.Brownian.BC.CyclicReroot
