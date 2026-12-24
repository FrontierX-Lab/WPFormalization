import Papers.WP.Proof.Spectral.Dense.CuspPenalty.OrderedPenaltyAlgebra

/-! The actual multiple-complement WP sectors satisfy the original
ordered coefficient bound, with the complete physical length simplex. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped Classical BigOperators ENNReal

namespace WP.V5.DenseGeometry
open WP WP.External WP.Critical WP.RandomGeometry WP.V5.CompetingCuts
open OrderedRootedAllocations

universe u v z w₁
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}

/-- The ordered coefficient factor, summed over the literal nonexceptional
branch genera and number of parallel cuffs within a fixed original sector. -/
def orderedPenaltySectorVolume (G : WeilPeterssonGeometry.{u,v} P)
    (g n r h l v₀ w₀ : ℕ) (θ : ℝ) : ℝ :=
  ∑ q : Fin w₀ → Fin (g+1), ∑ p : Fin w₀ → Fin (r+1),
    if AllowedShape g r h l v₀ w₀ (fun j => (p j).val) (fun j => (q j).val) then
      actualOrderedPenaltyZeroVolumeFactor P G g n h l v₀ w₀
        (fun j => (p j).val) (fun j => (q j).val) θ
    else 0

private theorem allowed_allocation_mass (g n r h l v₀ w₀ : ℕ)
    (hst : Stable g n) (θ : ℝ) :
    (∑ A ∈ (Finset.univ : Finset (OrderedRootedAllocations g n r l v₀ w₀)).filter (fun A => A.Allowed h θ),
      penaltyRawVolume P h l v₀ w₀ (fun j => (A.2.1 j).val) (fun j => (A.1 j).val) A.histogram) /
      (volumeModel P g n*(r.factorial:ℝ)*(l.factorial:ℝ)*(v₀.factorial:ℝ)*(w₀.factorial:ℝ)) =
        orderedPenaltySectorVolume G g n r h l v₀ w₀ θ := by
  let M := (l+v₀)+w₀+1
  let D := volumeModel P g n*(r.factorial:ℝ)*(l.factorial:ℝ)*(v₀.factorial:ℝ)*(w₀.factorial:ℝ)
  let weight (A : OrderedRootedAllocations g n r l v₀ w₀) :=
    if A.Allowed h θ then
      penaltyRawVolume P h l v₀ w₀ (fun j => (A.2.1 j).val) (fun j => (A.1 j).val) A.histogram else 0
  rw [Finset.sum_filter]
  let _ (p : Fin w₀ → Fin (r+1)) : Fintype
      (CuffAssignments r (orderedBranchDegree (l:=l) (v:=v₀) fun j => (p j).val)) := by
    unfold CuffAssignments
    infer_instance
  change (∑ A : (_q : Fin w₀ → Fin (g+1)) × (p : Fin w₀ → Fin (r+1)) ×
    (Fin n → Fin M) × CuffAssignments r (orderedBranchDegree (l:=l) (v:=v₀) fun j => (p j).val),
      weight A) / D = _
  simp only [Fintype.sum_sigma,Fintype.sum_prod_type]
  rw [Finset.sum_div]
  unfold orderedPenaltySectorVolume
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro p _
  let p₀ : Fin w₀ → ℕ := fun j => (p j).val
  let q₀ : Fin w₀ → ℕ := fun j => (q j).val
  change _ = if AllowedShape g r h l v₀ w₀ p₀ q₀ then _ else 0
  by_cases hS : AllowedShape g r h l v₀ w₀ p₀ q₀
  · rw [ite_eq_left hS]
    have he (σ : Fin n → Fin M)
        (f : CuffAssignments r (orderedBranchDegree (l:=l) (v:=v₀) p₀)) :
        weight ⟨q,p,σ,f⟩ = penaltyRawVolumeTerm P h l v₀ w₀ p₀ q₀ θ (cutCuspHistogram σ) := by
      let A : OrderedRootedAllocations g n r l v₀ w₀ := ⟨q,p,σ,f⟩
      have hh :
          A.Allowed h θ ↔ cutCuspHistogram σ 0 ≤ ⌊θ*(complexity h r:ℝ)⌋₊ ∧
            ∀ j : Fin M, Stable (orderedPenaltyGenus h l v₀ w₀ q₀ j)
              (orderedPenaltyDegree l v₀ w₀ p₀ j + cutCuspHistogram σ j) := by
        rw [allowed_iff]
        exact ⟨fun ha => ha.2, fun ha => ⟨hS,ha⟩⟩
      change weight A = _
      unfold weight penaltyRawVolumeTerm
      rw [hS.2.2]
      by_cases hA : A.Allowed h θ
      · rw [ite_eq_left hA,ite_eq_left (hh.mp hA)]
        rfl
      · rw [ite_eq_right hA,ite_eq_right (mt hh.mpr hA)]
    simp only [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    rw [← Finset.mul_sum,← Nat.card_eq_fintype_card]
    exact penalty_ordered_allocation_sum P G g n r h l v₀ w₀ p₀ q₀ hS.2.2 hst θ
  · rw [ite_eq_right hS]
    have he (σ : Fin n → Fin M)
        (f : CuffAssignments r (orderedBranchDegree (l:=l) (v:=v₀) p₀)) :
        weight ⟨q,p,σ,f⟩ = 0 :=
      ite_eq_right (fun ha => hS ((allowed_iff _ h θ).mp ha).1)
    simp only [he,Finset.sum_const_zero,zero_div]

private theorem catalogue_volume_term_nonneg (g n r h l v₀ w₀ : ℕ)
    (A : OrderedRootedAllocations g n r l v₀ w₀) (hr : 1 ≤ r) (θ : ℝ) (hA : A.Allowed h θ) :
    0 ≤ penaltyRawVolume P h l v₀ w₀ (fun j => (A.2.1 j).val) (fun j => (A.1 j).val) A.histogram := by
  unfold penaltyRawVolume
  apply Finset.prod_nonneg
  intro j _
  exact volumeModel_nonneg_nonempty P _ _ (by
    change 1 ≤ orderedPenaltyDegree l v₀ w₀ _ j + cutCuspHistogram A.2.2.1 j
    rw [← A.catalogue_boundary_eq h j]
    exact A.catalogue_boundary_pos h hr (fun i => (hA.1 i).1) j)

theorem ordered_penalty_sector_volume_nonneg (g n r h l v₀ w₀ : ℕ) (θ : ℝ)
    (hst : Stable g n) (hn : 1 ≤ n) (hr : 1 ≤ r) :
    0 ≤ orderedPenaltySectorVolume G g n r h l v₀ w₀ θ := by
  rw [←allowed_allocation_mass (G:=G) g n r h l v₀ w₀ hst θ]
  apply div_nonneg
  · exact Finset.sum_nonneg (fun A ha =>
      catalogue_volume_term_nonneg g n r h l v₀ w₀ A hr θ (Finset.mem_filter.mp ha).2)
  · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (volumeModel_nonneg_nonempty P g n hn) (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

variable {H : HyperbolicCurveGeometry.{u,v,w₁} G} (T : MulticurveTopology.{u,v,w₁,z} G H)

/-- The original unordered rooted sector bound with all individual
cusp labels, all parallel cut cuffs, the original central truncation,
and the exact D factor of (R.5)–(R.6). -/
theorem unordered_penalty_sector_upper (RG : MulticurveRestrictionGeometry G H T)
    (MI : MirzakhaniIntegration G H T) {g n r h l v₀ w₀ : ℕ}
    (hst : Stable g n) (hn : 1 ≤ n) (h11 : (g,n) ≠ (1,1)) (h20 : (g,n) ≠ (2,0))
    (hr : 1 ≤ r) (θ L : ℝ) (hL : 0 ≤ L) :
    (∫⁻ X, unorderedPenaltySectorCount T (r:=r) h l v₀ w₀ θ L X ∂wpProbability G g n) ≤
      ENNReal.ofReal ((Real.exp L*L^(2*r)/((2*r).factorial:ℝ)) *
        orderedPenaltySectorVolume G g n r h l v₀ w₀ θ) := by
  let S := (Finset.univ : Finset (OrderedRootedAllocations g n r l v₀ w₀)).filter (fun A => A.Allowed h θ)
  let Z := S.image (fun A => A.catalogue)
  let V (A : OrderedRootedAllocations g n r l v₀ w₀) :=
    penaltyRawVolume P h l v₀ w₀ (fun j => (A.2.1 j).val) (fun j => (A.1 j).val) A.histogram
  let I := Real.exp L*L^(2*r)/((2*r).factorial:ℝ)
  have hVp : 0 < volumeModel P g n := by
    rw [← WP.Geometry.cuspVolume_eq_volumeModel P G g n hst]
    exact WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G g n hst hn
  have hMass : G.wpMeasure g n (fun _ => 0) univ = ENNReal.ofReal (volumeModel P g n) := by
    rw [← WP.Geometry.cuspVolume_eq_volumeModel P G g n hst]
    exact (ENNReal.ofReal_toReal (G.finite_volume g n _ hst (by simp))).symm
  have hZ (t : ActualPenaltyPresentations T g n r h l v₀ w₀ θ) :
      actualPenaltyPresentationCode T hr t ∈ Z := by
    exact Finset.mem_image.mpr ⟨ofActual T hr t,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,ofActual_allowed T hr t⟩,ofActual_catalogue T hr t⟩
  have hSI (A : OrderedRootedAllocations g n r l v₀ w₀) (ha : A ∈ S) :
      (∫⁻ x : Fin r → ℝ in {x | ∀ j, 0 ≤ x j},
        sumLengthTest r L x * ENNReal.ofReal ((A.catalogue.cutData h).volumeProduct G x) *
          ∏ j, ENNReal.ofReal (x j)) ≤ ENNReal.ofReal (I*V A) := by
    have hA := (Finset.mem_filter.mp ha).2
    have hs (j : Fin (A.catalogue.cutData h).components) :
        Stable ((A.catalogue.cutData h).genus j) ((A.catalogue.cutData h).boundaryCount j) := by
      rw [A.catalogue_genus_eq, A.catalogue_boundary_eq]
      exact hA.2.2.2 j
    have hV : cutCuspVolume P (A.catalogue.cutData h) = V A := by
      unfold cutCuspVolume
      change (∏ j : Fin ((l+v₀)+w₀+1),
        volumeModel P ((A.catalogue.cutData h).genus j) ((A.catalogue.cutData h).boundaryCount j)) = _
      simp_rw [A.catalogue_genus_eq, A.catalogue_boundary_eq]
      rfl
    refine (actual_cut_simplex_integral_upper G (A.catalogue.cutData h) hs
      (A.catalogue_boundary_pos h hr (fun i => (hA.1 i).1)) hr L hL).trans_eq ?_
    rw [hV]
    congr 1
    dsimp only [I]
    ring
  refine (unordered_penalty_sector_catalogue_upper T hr RG MI hst h11 h20 Z hZ L).trans ?_
  have hI : 0 ≤ I := by dsimp only [I]; positivity
  let C : ℕ := l.factorial*v₀.factorial*w₀.factorial
  have hC : 0 < (C:ℝ) := by dsimp only [C]; positivity
  have hR : 0 < (r.factorial:ℝ) := by positivity
  calc
    _ ≤ (G.wpMeasure g n (fun _ => 0) univ)⁻¹ * (r.factorial : ℝ≥0∞)⁻¹ *
      ((C:ℝ≥0∞)⁻¹ * ∑ A ∈ S, ENNReal.ofReal (I*V A)) := by
      apply mul_le_mul' le_rfl
      apply mul_le_mul' le_rfl
      unfold Z
      rw [Finset.sum_image catalogue_injective.injOn]
      exact Finset.sum_le_sum hSI
    _ = _ := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun A ha =>
        mul_nonneg hI (catalogue_volume_term_nonneg g n r h l v₀ w₀ A hr θ (Finset.mem_filter.mp ha).2)),
        ← Finset.mul_sum, hMass, ← ENNReal.ofReal_natCast C, ← ENNReal.ofReal_natCast r.factorial,
        ← ENNReal.ofReal_inv_of_pos hVp, ← ENNReal.ofReal_inv_of_pos hR, ← ENNReal.ofReal_inv_of_pos hC,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hC.le), ← ENNReal.ofReal_mul (inv_nonneg.mpr hVp.le),
        ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hVp.le) (inv_nonneg.mpr hR.le))]
      congr 1
      rw [← allowed_allocation_mass (G:=G) g n r h l v₀ w₀ hst θ]
      change _ = I * ((∑ A ∈ S, V A) /
        (volumeModel P g n*(r.factorial:ℝ)*(l.factorial:ℝ)*(v₀.factorial:ℝ)*(w₀.factorial:ℝ)))
      dsimp only [C]
      push_cast
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring

end WP.V5.DenseGeometry
