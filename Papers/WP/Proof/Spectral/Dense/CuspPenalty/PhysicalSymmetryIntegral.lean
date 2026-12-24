import Papers.WP.Proof.Spectral.Dense.CuspPenalty.OrderedPenaltyIntegralReindex
import Papers.WP.Proof.Spectral.Dense.CuspPenalty.OrderedPenaltyAlgebra

/-! Exact physical symmetry bookkeeping in (R.6), before the simplex
estimate (R.7). Equal size allocations are equivalent by physical edge
permutations, preserving the actual WP volume integrand, not just a bound. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped Classical BigOperators ENNReal

namespace WP.V5.DenseGeometry
open WP WP.External WP.Critical WP.RandomGeometry WP.V5.CompetingCuts OrderedRootedAllocations
universe u v z w₁
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
variable {g n r h l v₀ w₀ : ℕ}

private abbrev BranchCuffAssignments (p : Fin w₀ → Fin (r+1)) :=
  CuffAssignments r (orderedBranchDegree (l:=l) (v:=v₀) (fun i => (p i).val))

private def allowedCuspLabeling (q : Fin w₀ → Fin (g+1)) (p : Fin w₀ → Fin (r+1))
    (σ : Fin n → Fin ((l+v₀)+w₀+1)) (h : ℕ) (θ : ℝ) : Prop :=
  cutCuspHistogram σ 0 ≤ ⌊θ*(complexity h r:ℝ)⌋₊ ∧
    ∀ j : Fin ((l+v₀)+w₀+1), Stable (orderedPenaltyGenus h l v₀ w₀ (fun i => (q i).val) j)
      (orderedPenaltyDegree l v₀ w₀ (fun i => (p i).val) j+cutCuspHistogram σ j)

/-- The original ordered term is one whole labelled cusp assignment.
The choice of how its parallel cuffs are enumerated has no effect on
its actual length integral. -/
def orderedPenaltyIntegralTerm (G : WeilPeterssonGeometry.{u,v} P)
    (q : Fin w₀ → Fin (g+1)) (p : Fin w₀ → Fin (r+1))
    (σ : Fin n → Fin ((l+v₀)+w₀+1)) (h : ℕ) (θ L : ℝ) : ℝ≥0∞ :=
  if hf : Nonempty (BranchCuffAssignments (l:=l) (v₀:=v₀) p) then
    if allowedCuspLabeling q p σ h θ then
      let A : OrderedRootedAllocations g n r l v₀ w₀ := ⟨q,p,σ,hf.some⟩
      actualPenaltyLengthIntegral G (A.catalogue.cutData h) L
    else 0
  else 0

private theorem cuff_assignment_divisor (p : Fin w₀ → Fin (r+1))
    (hr : l+2*v₀+∑ i,(p i).val=r) :
    (r.factorial:ℝ≥0∞)⁻¹ * ((l.factorial*v₀.factorial*w₀.factorial : ℕ):ℝ≥0∞)⁻¹ *
      (Nat.card (BranchCuffAssignments (l:=l) (v₀:=v₀) p):ℝ≥0∞) =
        (ENNReal.ofReal (allocationDivisor l v₀ w₀ (fun i => (p i).val)))⁻¹ := by
  let N := Nat.card (BranchCuffAssignments (l:=l) (v₀:=v₀) p)
  let C := l.factorial*v₀.factorial*w₀.factorial
  let D := allocationDivisor l v₀ w₀ (fun i => (p i).val)
  have hR : 0 < (r.factorial:ℝ) := by positivity
  have hC : 0 < (C:ℝ) := by dsimp only [C]; positivity
  have hD : 0 < D := by dsimp only [D,allocationDivisor]; positivity
  have hf := cuff_assignments_factor_real (fun i => (p i).val) hr
  change (r.factorial:ℝ≥0∞)⁻¹ * (C:ℝ≥0∞)⁻¹ * (N:ℝ≥0∞) = (ENNReal.ofReal D)⁻¹
  rw [←ENNReal.ofReal_natCast N,←ENNReal.ofReal_natCast C,←ENNReal.ofReal_natCast r.factorial,
    ←ENNReal.ofReal_inv_of_pos hR,←ENNReal.ofReal_inv_of_pos hC,←ENNReal.ofReal_inv_of_pos hD,
    ←ENNReal.ofReal_mul (inv_nonneg.mpr hR.le),
    ←ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hR.le) (inv_nonneg.mpr hC.le))]
  congr 1
  rw [←hf]
  dsimp only [C]
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

private theorem allocation_integral_regroup (θ L : ℝ) :
    (r.factorial:ℝ≥0∞)⁻¹ * (((l.factorial*v₀.factorial*w₀.factorial : ℕ):ℝ≥0∞)⁻¹ *
      ∑ A ∈ (Finset.univ : Finset (OrderedRootedAllocations g n r l v₀ w₀)).filter
        (fun A => A.Allowed h θ), actualPenaltyLengthIntegral G (A.catalogue.cutData h) L) =
    ∑ q : Fin w₀ → Fin (g+1), ∑ p : Fin w₀ → Fin (r+1),
      if AllowedShape g r h l v₀ w₀ (fun j => (p j).val) (fun j => (q j).val) then
        (ENNReal.ofReal (allocationDivisor l v₀ w₀ (fun j => (p j).val)))⁻¹ *
          ∑ σ : Fin n → Fin ((l+v₀)+w₀+1), orderedPenaltyIntegralTerm G q p σ h θ L
      else 0 := by
  let M := (l+v₀)+w₀+1
  let weight (A : OrderedRootedAllocations g n r l v₀ w₀) :=
    if A.Allowed h θ then actualPenaltyLengthIntegral G (A.catalogue.cutData h) L else 0
  let K : ℝ≥0∞ := (r.factorial:ℝ≥0∞)⁻¹ * (((l.factorial*v₀.factorial*w₀.factorial : ℕ):ℝ≥0∞)⁻¹)
  let _ (p : Fin w₀ → Fin (r+1)) : Fintype (BranchCuffAssignments (l:=l) (v₀:=v₀) p) := by
    unfold BranchCuffAssignments CuffAssignments
    infer_instance
  rw [Finset.sum_filter,←mul_assoc]
  change K * (∑ A : (_q : Fin w₀ → Fin (g+1)) × (p : Fin w₀ → Fin (r+1)) ×
    (Fin n → Fin M) × BranchCuffAssignments (l:=l) (v₀:=v₀) p, weight A) = _
  simp only [Fintype.sum_sigma,Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro p _
  let p₀ : Fin w₀ → ℕ := fun j => (p j).val
  let q₀ : Fin w₀ → ℕ := fun j => (q j).val
  by_cases hs : AllowedShape g r h l v₀ w₀ p₀ q₀
  · have hsa : AllowedShape g r h l v₀ w₀ (fun j => (p j).val) (fun j => (q j).val) := hs
    rw [ite_eq_left hsa]
    have he (σ : Fin n → Fin M) (f : BranchCuffAssignments (l:=l) (v₀:=v₀) p) :
        weight ⟨q,p,σ,f⟩ = orderedPenaltyIntegralTerm G q p σ h θ L := by
      let A : OrderedRootedAllocations g n r l v₀ w₀ := ⟨q,p,σ,f⟩
      have hh : A.Allowed h θ ↔ allowedCuspLabeling q p σ h θ := by
        rw [allowed_iff]
        exact ⟨fun ha => ha.2,fun ha => ⟨hs,ha⟩⟩
      change weight A=_
      unfold weight orderedPenaltyIntegralTerm
      let hf : Nonempty (BranchCuffAssignments (l:=l) (v₀:=v₀) p) := ⟨f⟩
      rw [dite_eq_left hf]
      by_cases hA : A.Allowed h θ
      · rw [ite_eq_left hA,ite_eq_left (hh.mp hA)]
        exact actual_penalty_length_integral_assignment G q p σ f hf.some h L (hh.mp hA).2
      · rw [ite_eq_right hA,ite_eq_right (mt hh.mpr hA)]
    apply Finset.sum_congr rfl
    intro σ _
    simp only [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card]
    let N : ℝ≥0∞ := Nat.card (BranchCuffAssignments (l:=l) (v₀:=v₀) p)
    have hK : K*N = (ENNReal.ofReal (allocationDivisor l v₀ w₀ p₀))⁻¹ :=
      cuff_assignment_divisor p hs.2.2
    change N * (K * orderedPenaltyIntegralTerm G q p σ h θ L) = _
    rw [mul_left_comm N K,←mul_assoc,hK]
  · have hsa : ¬ AllowedShape g r h l v₀ w₀ (fun j => (p j).val) (fun j => (q j).val) := hs
    rw [ite_eq_right hsa]
    have he (σ : Fin n → Fin M) (f : BranchCuffAssignments (l:=l) (v₀:=v₀) p) :
        weight ⟨q,p,σ,f⟩ = 0 :=
      ite_eq_right (fun ha => hs ((allowed_iff _ h θ).mp ha).1)
    simp only [he,Finset.sum_const_zero,mul_zero]

variable {H : HyperbolicCurveGeometry.{u,v,w₁} G} (T : MulticurveTopology.{u,v,w₁,z} G H)

/-- (R.6) itself, for the original physical marked unordered cuts.
The right-hand side is the true ordered length integral times the
reciprocal of D, before bounding any length or zero-boundary factor. -/
theorem unordered_penalty_sector_symmetry_integral_upper (RG : MulticurveRestrictionGeometry G H T)
    (MI : MirzakhaniIntegration G H T) (hst : Stable g n) (h11 : (g,n) ≠ (1,1)) (h20 : (g,n) ≠ (2,0))
    (hr : 1 ≤ r) (θ L : ℝ) :
    (∫⁻ X, unorderedPenaltySectorCount T (r:=r) h l v₀ w₀ θ L X ∂wpProbability G g n) ≤
      (G.wpMeasure g n (fun _ => 0) univ)⁻¹ *
      ∑ q : Fin w₀ → Fin (g+1), ∑ p : Fin w₀ → Fin (r+1),
        if AllowedShape g r h l v₀ w₀ (fun j => (p j).val) (fun j => (q j).val) then
          (ENNReal.ofReal (allocationDivisor l v₀ w₀ (fun j => (p j).val)))⁻¹ *
            ∑ σ : Fin n → Fin ((l+v₀)+w₀+1), orderedPenaltyIntegralTerm G q p σ h θ L
        else 0 := by
  let S := (Finset.univ : Finset (OrderedRootedAllocations g n r l v₀ w₀)).filter (fun A => A.Allowed h θ)
  let Z := S.image (fun A => A.catalogue)
  have hZ (t : ActualPenaltyPresentations T g n r h l v₀ w₀ θ) :
      actualPenaltyPresentationCode T hr t ∈ Z := by
    exact Finset.mem_image.mpr ⟨ofActual T hr t,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,ofActual_allowed T hr t⟩,ofActual_catalogue T hr t⟩
  refine (unordered_penalty_sector_catalogue_upper T hr RG MI hst h11 h20 Z hZ L).trans_eq ?_
  change (_ * (r.factorial:ℝ≥0∞)⁻¹) *
    (((l.factorial*v₀.factorial*w₀.factorial : ℕ):ℝ≥0∞)⁻¹ *
      ∑ A ∈ Z, actualPenaltyLengthIntegral G (A.cutData h) L) = _
  unfold Z
  rw [Finset.sum_image catalogue_injective.injOn,mul_assoc]
  exact congrArg (fun z => (G.wpMeasure g n (fun _ => 0) univ)⁻¹*z)
    (allocation_integral_regroup (G:=G) (g:=g) (n:=n) (r:=r) (h:=h) (l:=l) (v₀:=v₀) (w₀:=w₀) θ L)

end WP.V5.DenseGeometry
