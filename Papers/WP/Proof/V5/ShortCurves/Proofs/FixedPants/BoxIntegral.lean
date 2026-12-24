import Papers.WP.Proof.V5.ShortCurves.Proofs.FixedPants.Profile

/-! Integrating the genuine topology-uniform bounded-boundary approximation
on the original fixed physical box, with every Jacobian and genus retained. -/

noncomputable section
namespace WP.V5.Stage1.FixedPants
open Set Filter MeasureTheory Task2.ShortCurves RandomGeometry
open scoped Topology BigOperators

lemma activeBoundaryLengths_append (r k : ℕ) (x : Fin r → ℝ) :
    activeBoundaryLengths (show r ≤ r+k by omega) x =
      Fin.append x (fun _ : Fin k => 0) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    have he : Fin.castAdd k j = Fin.castLE (show r ≤ r+k by omega) j := Fin.ext rfl
    rw [he]
    exact activeBoundaryLengths_apply _ x j
  · rw [Fin.append_right]
    exact activeBoundaryLengths_eq_zero _ x _ (by change r ≤ r+j.val; omega)

lemma activeBoundaryLengths_product {r m : ℕ} (hr : r ≤ m) (x : Fin r → ℝ) (Y : ℝ) :
    (∏ i : Fin m, boundaryFactor Y (activeBoundaryLengths hr x i)) =
      ∏ i : Fin r, boundaryFactor Y (x i) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [activeBoundaryLengths_append, Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, boundaryFactor_zero_length,
    Finset.prod_const_one, mul_one]

lemma activeBoundaryLengths_le {r m : ℕ} (hr : r ≤ m) (x : Fin r → ℝ) (L : ℝ)
    (hL : 0 ≤ L) (hx : ∀ i, x i ≤ L) : ∀ i, activeBoundaryLengths hr x i ≤ L := by
  intro i
  by_cases hi : i.val < r
  · let j : Fin r := ⟨i.val,hi⟩
    have he : Fin.castLE hr j = i := Fin.ext rfl
    rw [← he, activeBoundaryLengths_apply]
    exact hx j
  · rw [activeBoundaryLengths_eq_zero hr x i (by omega)]
    exact hL

lemma weighted_profile_integrable (r : ℕ) (Y L : ℝ) (hY : Y ∈ Icc (0 : ℝ) y₀) :
    Integrable (fun x : Fin r → ℝ => ∏ i, (x i*boundaryFactor Y (x i)))
      (pantsBoxMeasure r L) := by
  apply pantsBoxMeasure_integrable_continuous
  apply continuous_finsetProd
  intro i _hi
  exact (continuous_apply i).mul ((boundaryFactor_length_continuous Y hY).comp (continuous_apply i))

lemma weightedBoxIntegral_profile_uniform (P : PsiTheory) (r : ℕ) (hr : 1 ≤ r)
    (L : ℝ) (hL : 0 < L) :
    ∀ ε : ℝ, 0 < ε → ∃ G : ℕ, ∀ g : ℕ, G ≤ g →
      ∀ m : ℕ, ∀ hm : r ≤ m,
        |weightedBoxIntegral P g m r hm L /
          (volumeModel P g m * (pantsBoundaryMass (densityY ((m : ℝ)/g)) L/2)^r)-1| ≤ ε := by
  intro ε hε
  obtain ⟨G,hbound⟩ := bounded_boundaries_proof P r hr L hL.le ε hε
  refine ⟨G+2,?_⟩
  intro g hg m hm
  let Y := densityY ((m : ℝ)/g)
  have hg2 : 2 ≤ g := by omega
  have hY : Y ∈ Icc (0 : ℝ) y₀ :=
    ⟨(Analysis.densityY_spec _ (by positivity)).1.1,(Analysis.densityY_spec _ (by positivity)).1.2.le⟩
  have hv : 0 < volumeModel P g m :=
    diagonal_volume_pos_nonempty P g m (by omega) (by unfold Stable; omega)
  have hB : 0 < pantsBoundaryMass Y L/2 := div_pos (pantsBoundaryMass_pos Y L hY hL) (by norm_num)
  have hden : 0 < volumeModel P g m*(pantsBoundaryMass Y L/2)^r :=
    mul_pos hv (pow_pos hB r)
  let f : (Fin r → ℝ) → ℝ := fun x => ∏ i, (x i*boundaryFactor Y (x i))
  have hf : Integrable f (pantsBoxMeasure r L) := weighted_profile_integrable r Y L hY
  have hi := weightedBoxIntegral_integrable P g m r hm L
  have hl : Integrable (fun x => (1-ε)*volumeModel P g m*f x) (pantsBoxMeasure r L) :=
    hf.const_mul _
  have hu : Integrable (fun x => (1+ε)*volumeModel P g m*f x) (pantsBoxMeasure r L) :=
    hf.const_mul _
  have hpoint : ∀ᵐ x ∂(pantsBoxMeasure r L),
      (1-ε)*volumeModel P g m*f x ≤
        boundaryVolumeModel P g m (activeBoundaryLengths hm x)*(∏ i, x i) ∧
      boundaryVolumeModel P g m (activeBoundaryLengths hm x)*(∏ i, x i) ≤
        (1+ε)*volumeModel P g m*f x := by
    filter_upwards [pantsBoxMeasure_ae_mem r L] with x hx
    have hx0 : ∀ i, 0 ≤ x i := fun i => (hx i).1
    have hb := hbound g (by omega) m hm (activeBoundaryLengths hm x)
      (activeBoundaryLengths_nonneg hm x hx0)
      (activeBoundaryLengths_le hm x L hL.le (fun i => (hx i).2))
      (fun i hi => activeBoundaryLengths_eq_zero hm x i hi)
    rw [activeBoundaryLengths_product hm x] at hb
    have hp : 0 < volumeModel P g m*(∏ i, boundaryFactor Y (x i)) :=
      mul_pos hv (Finset.prod_pos (fun i _ => boundaryFactor_pos Y (x i)))
    change |boundaryVolumeModel P g m (activeBoundaryLengths hm x) /
      (volumeModel P g m*(∏ i, boundaryFactor Y (x i)))-1| ≤ ε at hb
    have hlo : (1-ε)*(volumeModel P g m*(∏ i, boundaryFactor Y (x i))) ≤
        boundaryVolumeModel P g m (activeBoundaryLengths hm x) :=
      (le_div_iff₀ hp).mp (by linarith only [(abs_le.mp hb).1])
    have hup : boundaryVolumeModel P g m (activeBoundaryLengths hm x) ≤
        (1+ε)*(volumeModel P g m*(∏ i, boundaryFactor Y (x i))) :=
      (div_le_iff₀ hp).mp (by linarith only [(abs_le.mp hb).2])
    have hw : 0 ≤ ∏ i, x i := Finset.prod_nonneg (fun i _ => hx0 i)
    constructor
    · convert mul_le_mul_of_nonneg_right hlo hw using 1
      dsimp [f]
      rw [Finset.prod_mul_distrib]
      ring
    · convert mul_le_mul_of_nonneg_right hup hw using 1
      dsimp [f]
      rw [Finset.prod_mul_distrib]
      ring
  have hlo := integral_mono_ae hl hi (hpoint.mono fun _ hx => hx.1)
  have hup := integral_mono_ae hi hu (hpoint.mono fun _ hx => hx.2)
  change (∫ x, (1-ε)*volumeModel P g m*f x ∂(pantsBoxMeasure r L)) ≤
    weightedBoxIntegral P g m r hm L at hlo
  change weightedBoxIntegral P g m r hm L ≤
    (∫ x, (1+ε)*volumeModel P g m*f x ∂(pantsBoxMeasure r L)) at hup
  have hfint : (∫ x, f x ∂(pantsBoxMeasure r L)) = (pantsBoundaryMass Y L/2)^r :=
    pants_profile_box_integral r Y L hL.le
  rw [integral_const_mul, hfint] at hlo hup
  apply abs_le.mpr
  constructor
  · have hh := (le_div_iff₀ hden).mpr (by nlinarith only [hlo] :
      (1-ε)*(volumeModel P g m*(pantsBoundaryMass Y L/2)^r) ≤ weightedBoxIntegral P g m r hm L)
    linarith only [hh]
  · have hh := (div_le_iff₀ hden).mpr (by nlinarith only [hup] :
      weightedBoxIntegral P g m r hm L ≤ (1+ε)*(volumeModel P g m*(pantsBoundaryMass Y L/2)^r))
    linarith only [hh]

end WP.V5.Stage1.FixedPants
