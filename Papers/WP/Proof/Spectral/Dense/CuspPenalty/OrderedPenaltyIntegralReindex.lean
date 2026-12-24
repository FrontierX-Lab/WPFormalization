import Papers.WP.Proof.Spectral.Dense.CuspPenalty.OrderedRootedAllocation
import Papers.WP.Proof.Local.CutEdgeReindex.LengthMeasure

/-! Relabel the original r cuffs inside their actual total-length integral.
This keeps each parallel cuff and the same length/Jacobian measure. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped BigOperators Classical ENNReal

namespace WP.V5.DenseGeometry
open WP WP.External WP.Critical WP.V5.CutEdgeReindex WP.V5.CompetingCuts

private def cuffFibreEquiv {B : Type*} {r : ℕ} (p : B → ℕ) (f f' : CuffAssignments r p) (b : B) :
    {i : Fin r // f'.val i=b} ≃ {i : Fin r // f.val i=b} :=
  ((Finite.card_eq.mp ((f'.property b).trans (f.property b).symm)) : Nonempty _).some

/-- The finite physical permutation matching every cuff of a second
allocation to a cuff of the first, with no identified parallel labels. -/
def cuffAssignmentPermutation {B : Type*} {r : ℕ} (p : B → ℕ) (f f' : CuffAssignments r p) :
    Equiv.Perm (Fin r) :=
  (Equiv.sigmaFiberEquiv f'.val).symm.trans
    ((Equiv.sigmaCongrRight (cuffFibreEquiv p f f')).trans (Equiv.sigmaFiberEquiv f.val))

theorem cuff_assignment_permutation_spec {B : Type*} {r : ℕ} (p : B → ℕ)
    (f f' : CuffAssignments r p) (i : Fin r) :
    f.val (cuffAssignmentPermutation p f f' i) = f'.val i :=
  (cuffFibreEquiv p f f' (f'.val i) ⟨i,rfl⟩).property

universe u v
variable {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
  {n r : ℕ} {D : MulticurveCutData n r}

private theorem edge_pullback_volume (D : MulticurveCutData n r) (e : Equiv.Perm (Fin r))
    (x : Fin r → ℝ) (hx : ∀ i, 0 ≤ x i) (hst : ∀ c, Stable (D.genus c) (D.boundaryCount c)) :
    (edgePullback D e).volumeProduct G (x∘e) = D.volumeProduct G x := by
  unfold MulticurveCutData.volumeProduct
  apply Finset.prod_congr rfl
  intro c _
  change Fin D.components at c
  have hxe : ∀ i, 0 ≤ (x∘e) i := fun i => hx (e i)
  rw [WP.Geometry.wpVolume_eq_boundaryVolumeModel P G _ _ _ (edgePullback_stable D e hst c)
    ((edgePullback D e).boundaryLengths_nonneg (x∘e) hxe c),
    WP.Geometry.wpVolume_eq_boundaryVolumeModel P G _ _ _ (hst c)
      (D.boundaryLengths_nonneg _ hx c)]
  rw [← complete_boundary_length_vector D e x c]
  exact boundaryVolumeModel_reindex P (D.genus c) _ _ _ (completeBoundaryIndexEquiv D e c)

/-- The same ordered length factor as in the left and right sides of
(R.6), prior to using the bound of (R.7). -/
def actualPenaltyLengthIntegral (D : MulticurveCutData n r) (L : ℝ) : ℝ≥0∞ :=
  ∫⁻ x : Fin r → ℝ in {x | ∀ i, 0 ≤ x i},
    sumLengthTest r L x * ENNReal.ofReal (D.volumeProduct G x) * ∏ i, ENNReal.ofReal (x i)

/-- The original total-length integral is invariant under relabelling of
the actual cut edges, with the original nonnegative length measure. -/
theorem actual_penalty_length_integral_reindex (D : MulticurveCutData n r)
    (e : Equiv.Perm (Fin r)) (hst : ∀ c, Stable (D.genus c) (D.boundaryCount c)) (L : ℝ) :
    actualPenaltyLengthIntegral G (edgePullback D e) L = actualPenaltyLengthIntegral G D L := by
  let U : Set (Fin r → ℝ) := {x | ∀ i, 0 ≤ x i}
  let E := lengthVectorEquiv e
  have hU : MeasurableSet U := by
    have h : U = ⋂ i : Fin r, {x | (0:ℝ) ≤ x i} := by ext x; simp [U]
    rw [h]
    exact (isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))).measurableSet
  have hpre : E ⁻¹' U = U := by
    ext x
    change (∀ i, 0 ≤ x (e i)) ↔ ∀ i, 0 ≤ x i
    exact ⟨fun hx i => by obtain ⟨j,rfl⟩ := e.surjective i; exact hx j,fun hx i => hx (e i)⟩
  have hp := (lengthVectorEquiv_measurePreserving e).restrict_preimage_emb E.measurableEmbedding U
  rw [hpre] at hp
  unfold actualPenaltyLengthIntegral
  change (∫⁻ x in U, sumLengthTest r L x *
      ENNReal.ofReal ((edgePullback D e).volumeProduct G x) * ∏ i, ENNReal.ofReal (x i)) =
    ∫⁻ x in U, sumLengthTest r L x * ENNReal.ofReal (D.volumeProduct G x) * ∏ i, ENNReal.ofReal (x i)
  rw [← hp.lintegral_comp_emb E.measurableEmbedding]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hU] with x hx
  change sumLengthTest r L (x∘e) * ENNReal.ofReal ((edgePullback D e).volumeProduct G (x∘e)) *
      (∏ i, ENNReal.ofReal (x (e i))) =
    sumLengthTest r L x * ENNReal.ofReal (D.volumeProduct G x) * ∏ i, ENNReal.ofReal (x i)
  rw [edge_pullback_volume G D e x hx hst,Equiv.prod_comp e (fun i => ENNReal.ofReal (x i))]
  unfold sumLengthTest
  have hes : (∑ i, (x∘e) i) = ∑ i,x i := Equiv.sum_comp e x
  rw [hes]

variable {g l v₀ w₀ : ℕ}

/-- Cuff assignments with equal degrees contribute precisely the same
length integral for the same individually labelled cusp allocation. -/
theorem actual_penalty_length_integral_assignment
    (q : Fin w₀ → Fin (g+1)) (p : Fin w₀ → Fin (r+1))
    (σ : Fin n → Fin ((l+v₀)+w₀+1))
    (f f' : CuffAssignments r (orderedBranchDegree (l:=l) (v:=v₀) (fun j => (p j).val)))
    (h : ℕ) (L : ℝ)
    (hst : ∀ c : Fin ((l+v₀)+w₀+1), Stable
      (orderedPenaltyGenus h l v₀ w₀ (fun j => (q j).val) c)
      (orderedPenaltyDegree l v₀ w₀ (fun j => (p j).val) c + cutCuspHistogram σ c)) :
    let A : OrderedRootedAllocations g n r l v₀ w₀ := ⟨q,p,σ,f⟩
    let B : OrderedRootedAllocations g n r l v₀ w₀ := ⟨q,p,σ,f'⟩
    actualPenaltyLengthIntegral G (A.catalogue.cutData h) L =
      actualPenaltyLengthIntegral G (B.catalogue.cutData h) L := by
  intro A B
  let e := cuffAssignmentPermutation _ f f'
  have hs (c : Fin (A.catalogue.cutData h).components) :
      Stable ((A.catalogue.cutData h).genus c) ((A.catalogue.cutData h).boundaryCount c) := by
    rw [A.catalogue_genus_eq,A.catalogue_boundary_eq]
    exact hst c
  have hCut : edgePullback (A.catalogue.cutData h) e = B.catalogue.cutData h := by
    unfold edgePullback OrderedRootedCatalogue.cutData CutSkeleton.cutData
    congr 1
    funext a
    rcases a with ⟨i,j⟩
    change (if j=0 then 0 else orderedPenaltyVertexFin l v₀ w₀ (some (f.val (e i)))) =
      if j=0 then 0 else orderedPenaltyVertexFin l v₀ w₀ (some (f'.val i))
    rw [cuff_assignment_permutation_spec]
  rw [← hCut,actual_penalty_length_integral_reindex G _ e hs L]

end WP.V5.DenseGeometry
