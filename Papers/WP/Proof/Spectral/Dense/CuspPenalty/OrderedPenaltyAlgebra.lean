import Papers.WP.Proof.Spectral.Dense.CuspPenalty.OrderedRootedAllocation

/-! Count the original cusp labels and the distinct cuff allocations in the
ordered description of (R.6). The term uses the actual WP volumes in (R.5). -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Classical BigOperators

namespace WP.V5.DenseGeometry
open WP WP.External WP.Critical WP.RandomGeometry WP.V5.Stage1.GraphLabels

theorem cuff_assignments_factor_real {r l v w : ℕ} (p : Fin w → ℕ)
    (hr : l+2*v+∑ i,p i=r) :
    ((Nat.card (CuffAssignments r (orderedBranchDegree (l:=l) (v:=v) p)) : ℝ) /
      ((r.factorial:ℝ)*(l.factorial:ℝ)*(v.factorial:ℝ)*(w.factorial:ℝ))) =
      (allocationDivisor l v w p)⁻¹ := by
  have h := cuff_assignments_card_mul r (orderedBranchDegree (l:=l) (v:=v) p)
    ((ordered_branch_degree_sum (l:=l) (v:=v) p).trans hr)
  have hp :
      (∏ b : OrderedPenaltyBranches l v w, (orderedBranchDegree p b).factorial) =
        2^v*∏ i,(p i).factorial := by
    simp [orderedBranchDegree,Fintype.prod_sum_type]
  rw [hp] at h
  have hh :
      (Nat.card (CuffAssignments r (orderedBranchDegree (l:=l) (v:=v) p)) : ℝ) *
        ((2:ℝ)^v*∏ i,((p i).factorial:ℝ)) = (r.factorial:ℝ) := by exact_mod_cast h
  have hd : allocationDivisor l v w p =
      (l.factorial:ℝ)*(v.factorial:ℝ)*(w.factorial:ℝ)*((2:ℝ)^v*∏ i,((p i).factorial:ℝ)) := by
    dsimp only [allocationDivisor]
    push_cast
    ring
  rw [hd]
  field_simp
  linear_combination hh

universe u v₁
variable (P : PsiTheory)

def penaltyRawVolume (h l v w : ℕ) (p q : Fin w → ℕ) (m : Fin ((l+v)+w+1) → ℕ) : ℝ :=
  ∏ i, volumeModel P (orderedPenaltyGenus h l v w q i) (orderedPenaltyDegree l v w p i+m i)

/-- The volume product with exactly the original central cusp and
stability filters. -/
def penaltyRawVolumeTerm (h l v w : ℕ) (p q : Fin w → ℕ) (θ : ℝ)
    (m : Fin ((l+v)+w+1) → ℕ) : ℝ :=
  if m 0 ≤ ⌊θ*(complexity h (l+2*v+∑ i,p i):ℝ)⌋₊ ∧
      (∀ i, Stable (orderedPenaltyGenus h l v w q i) (orderedPenaltyDegree l v w p i + m i)) then
    penaltyRawVolume P h l v w p q m else 0

private theorem allocation_term_volume (G : WeilPeterssonGeometry.{u,v₁} P)
    (g n h l v w : ℕ) (p q : Fin w → ℕ) (hP : Stable g n) (θ : ℝ)
    (m : Fin ((l+v)+w+1) → ℕ) :
    orderedPenaltyAllocationTerm P G g n h l v w p q θ m =
      ((n.factorial:ℝ)/∏ i,((m i).factorial:ℝ)) *
        penaltyRawVolumeTerm P h l v w p q θ m / volumeModel P g n := by
  unfold orderedPenaltyAllocationTerm penaltyRawVolumeTerm
  dsimp only
  by_cases hCut : m 0 ≤ ⌊θ*(complexity h (l+2*v+∑ i,p i):ℝ)⌋₊
  · by_cases hSt : ∀ i, Stable (orderedPenaltyGenus h l v w q i) (orderedPenaltyDegree l v w p i + m i)
    · rw [ite_eq_left hCut,ite_eq_left hSt,ite_eq_left ⟨hCut,hSt⟩]
      let ag := orderedPenaltyGenus h l v w q
      let bg := orderedPenaltyDegree l v w p
      have hLengths (i : Fin ((l+v)+w+1)) :
          WP.Task2.CoefficientsWindows.extendBoundaryLengths (bg i+m i) (fun _ : Fin (bg i) => (0:ℝ)) =
            fun _ => 0 := by
        funext j
        simp [WP.Task2.CoefficientsWindows.extendBoundaryLengths]
      have hVol (i : Fin ((l+v)+w+1)) :
          wpVolume G (ag i) (bg i+m i)
            (WP.Task2.CoefficientsWindows.extendBoundaryLengths (bg i+m i)
              (fun _ : Fin (bg i) => (0:ℝ))) =
            volumeModel P (ag i) (bg i+m i) := by
        rw [hLengths]
        exact WP.Geometry.cuspVolume_eq_volumeModel P G _ _ (hSt i)
      unfold labeledGraphTerm carrierVolumeProduct exteriorVolumeProduct penaltyRawVolume
      change (∏ i : Fin 0, _) * (n.factorial:ℝ) *
        (∏ i, wpVolume G (ag i) (bg i+m i)
          (WP.Task2.CoefficientsWindows.extendBoundaryLengths (bg i+m i) (fun _ : Fin (bg i) => 0))) /
          ((∏ i : Fin 0, _)*(∏ i,((m i).factorial:ℝ))*cuspVolume G g n) = _
      simp only [Finset.univ_eq_empty,Finset.prod_empty,one_mul,hVol,
        WP.Geometry.cuspVolume_eq_volumeModel P G g n hP]
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    · simp [hCut,hSt]
  · simp [hCut]

/-- The sum over all individual labels is exactly (R.5)'s cusp multinomial
and the same normalized components. -/
theorem penalty_cusp_histogram_sum (G : WeilPeterssonGeometry.{u,v₁} P)
    (g n h l v w : ℕ) (p q : Fin w → ℕ) (hP : Stable g n) (θ : ℝ) :
    (∑ σ : Fin n → Fin ((l+v)+w+1), penaltyRawVolumeTerm P h l v w p q θ (cutCuspHistogram σ)) /
      volumeModel P g n =
      ∑ m ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin ((l+v)+w+1))) n,
        orderedPenaltyAllocationTerm P G g n h l v w p q θ m := by
  rw [← Finset.sum_fiberwise_of_maps_to
    (fun σ (_ : σ ∈ (Finset.univ : Finset (Fin n → Fin ((l+v)+w+1)))) => cutCuspHistogram_mem σ),
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro m hm
  have hsum : m.sum (fun _ j => j) = n := by
    have h := (Finset.mem_finsuppAntidiag.mp hm).1
    rw [Finsupp.sum_of_support_subset m (Finset.subset_univ _) (fun _ j => j) (by simp)]
    exact h
  have he : ∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Fin ((l+v)+w+1) => cutCuspHistogram σ=m),
      penaltyRawVolumeTerm P h l v w p q θ (cutCuspHistogram σ) =
      ∑ _σ ∈ Finset.univ.filter (fun σ : Fin n → Fin ((l+v)+w+1) => cutCuspHistogram σ=m),
        penaltyRawVolumeTerm P h l v w p q θ m := by
    apply Finset.sum_congr rfl
    intro σ hσ
    rw [(Finset.mem_filter.mp hσ).2]
  rw [he, Finset.sum_const,nsmul_eq_mul,cutCuspLabels_card_real _ _ m hsum,
    allocation_term_volume P G g n h l v w p q hP θ m]

/-- All physical cuff allocations and all individual cusp labels, divided
by the auxiliary edge and branch orders, give exactly (R.5)'s divisor. -/
theorem penalty_ordered_allocation_sum (G : WeilPeterssonGeometry.{u,v₁} P)
    (g n r h l v w : ℕ) (p q : Fin w → ℕ) (hr : l+2*v+∑ i,p i=r) (hP : Stable g n) (θ : ℝ) :
    (Nat.card (CuffAssignments r (orderedBranchDegree (l:=l) (v:=v) p)) : ℝ) *
      (∑ σ : Fin n → Fin ((l+v)+w+1), penaltyRawVolumeTerm P h l v w p q θ (cutCuspHistogram σ)) /
      (volumeModel P g n * (r.factorial:ℝ)*(l.factorial:ℝ)*(v.factorial:ℝ)*(w.factorial:ℝ)) =
        actualOrderedPenaltyZeroVolumeFactor P G g n h l v w p q θ := by
  have hf := cuff_assignments_factor_real p hr
  have hs := penalty_cusp_histogram_sum P G g n h l v w p q hP θ
  unfold actualOrderedPenaltyZeroVolumeFactor
  rw [← hs,div_eq_mul_inv _ (allocationDivisor l v w p),← hf]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end WP.V5.DenseGeometry
