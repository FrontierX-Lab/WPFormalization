import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningOriginalAttachments
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningRetainedStarLower

/-! Borel measurability of the Q.7 attachment norm for each fixed original
cut incidence and its finitely many possible retained sets. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped BigOperators

namespace WP.V5.Stage1.PruningAttachment

open WP.External WP.V5.Stage1.PruningAttachmentDual
open WP.V5.Stage1.NativeRetainedStar WP.V5.Stage1.PruningRetainedStarLower

variable {α : Type*} [MeasurableSpace α]
  {n r : ℕ} (D : MulticurveCutData n r) (U : Fin r → Finset (Fin D.components))

/-- For a fixed retained set and component labeling, the original Gram
norm is a measurable function of the piece masses and edge conductances. -/
theorem measurable_originalAttachmentGramNorm
    (E : Finset (Fin r)) {J : Type*} [DecidableEq J] (component : Fin D.components → J)
    (m : α → Fin D.components → ℝ) (κ : α → Fin r → ℝ)
    (hm : Measurable m) (hκ : Measurable κ) :
    Measurable (fun x => originalAttachmentGramNorm D U E component (m x) (κ x)) := by
  classical
  let V (v : Fin D.components) := Finset.univ.filter (fun w => component w = component v)
  let vertex (i : Fin E.card) (s : Fin 2) := D.edgeVertex (selectedEdge E i, s)
  let β (x : α) (i : Fin E.card) (e : {e : Fin r // e ∉ E}) :=
    attachmentCoefficient D U (V (vertex i 1)) (m x) (vertex i 1) e.val -
      attachmentCoefficient D U (V (vertex i 0)) (m x) (vertex i 0) e.val
  have hMass (v : Fin D.components) : Measurable (fun x => m x v) :=
    (measurable_pi_apply v).comp hm
  have hCond (e : Fin r) : Measurable (fun x => κ x e) :=
    (measurable_pi_apply e).comp hκ
  have hCoef (v : Fin D.components) (e : Fin r) :
      Measurable (fun x => attachmentCoefficient D U (V v) (m x) v e) := by
    unfold attachmentCoefficient componentDescendantMass
    apply measurable_const.sub
    apply Measurable.div
    · refine Finset.measurable_sum _ (fun w _ => ?_)
      by_cases hw : w ∈ U e
      · simpa only [ite_eq_left hw] using hMass w
      · simpa only [ite_eq_right hw] using
          (measurable_const : Measurable (fun _ : α => (0 : ℝ)))
    · exact Finset.measurable_sum _ (fun w _ => hMass w)
  have hβ (i : Fin E.card) (e : {e : Fin r // e ∉ E}) :
      Measurable (fun x => β x i e) :=
    (hCoef (vertex i 1) e.val).sub (hCoef (vertex i 0) e.val)
  let gram (x : α) := scaledAttachmentGram
    (fun i : Fin E.card => κ x (selectedEdge E i)) (fun e : {e : Fin r // e ∉ E} => κ x e.val) (β x)
  have hGram : Measurable gram := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    dsimp [gram, scaledAttachmentGram]
    exact ((Real.continuous_sqrt.measurable.comp (hCond (selectedEdge E i))).mul
      (Finset.measurable_sum _ (fun e _ => ((hβ i e).mul (hβ j e)).div (hCond e.val)))).mul
        (Real.continuous_sqrt.measurable.comp (hCond (selectedEdge E j)))
  let toCLM : Matrix (Fin E.card) (Fin E.card) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin E.card) →L[ℝ] EuclideanSpace ℝ (Fin E.card)) :=
    (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toLinearMap
  change Measurable (fun x => ‖toCLM (gram x)‖)
  exact (toCLM.continuous_of_finiteDimensional.measurable.comp hGram).norm

/-- The physical retention test expressed in piece masses and edge
conductances on one fixed cut. -/
def retainedEdgesOfMass (m : Fin D.components → ℝ) (κ : Fin r → ℝ) (τ : ℝ) :
    Finset (Fin r) :=
  Finset.univ.filter fun e => 0 < ∑ v ∈ U e, m v ∧ κ e / (∑ v ∈ U e, m v) ≤ τ

/-- Each specific retained set is a measurable fiber of the length-data
retention test. -/
theorem measurableSet_retainedEdgesOfMass_eq
    (m : α → Fin D.components → ℝ) (κ : α → Fin r → ℝ) (τ : ℝ)
    (hm : Measurable m) (hκ : Measurable κ) (E : Finset (Fin r)) :
    MeasurableSet {x | retainedEdgesOfMass D U (m x) (κ x) τ = E} := by
  classical
  let W (e : Fin r) (x : α) := ∑ v ∈ U e, m x v
  let eligible (e : Fin r) := {x : α | 0 < W e x ∧ κ x e / W e x ≤ τ}
  have hEligible (e : Fin r) : MeasurableSet (eligible e) := by
    have hW : Measurable (W e) :=
      Finset.measurable_sum _ (fun v _ => (measurable_pi_apply v).comp hm)
    have hCon : Measurable (fun x => κ x e) := (measurable_pi_apply e).comp hκ
    exact (measurableSet_lt measurable_const hW).inter
      (measurableSet_le (hCon.div hW) measurable_const)
  have hEq : {x | retainedEdgesOfMass D U (m x) (κ x) τ = E} =
      ⋂ e : Fin r, if e ∈ E then eligible e else (eligible e)ᶜ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.ext_iff, retainedEdgesOfMass,
      Finset.mem_filter, Finset.mem_univ, true_and]
    apply forall_congr'
    intro e
    by_cases he : e ∈ E <;> simp [eligible, W, he]
  rw [hEq]
  refine MeasurableSet.iInter (fun e => ?_)
  by_cases he : e ∈ E
  · simpa only [ite_eq_left he] using hEligible e
  · simpa only [ite_eq_right he] using (hEligible e).compl

/-- The fixed-cut Q.7 observable. The selected component contributes its
actual attachment norm on the non-nesting and central-mass event. -/
def cutAttachmentGramObservable (m : Fin D.components → ℝ) (κ : Fin r → ℝ) (τ : ℝ) : ℝ :=
  let E := retainedEdgesOfMass D U m κ τ
  if (∀ e ∈ E, ∀ f ∈ E, ¬ U e ⊂ U f) ∧
      (∑ v, m v) / 2 ≤ ∑ v ∈ Finset.univ \ E.biUnion U, m v then
    originalAttachmentGramNorm D U E (componentIndex D U E) m κ
  else 0

/-- The actual selection, center area and operator norm are simultaneously
measurable when the original cut incidence and edge labels are fixed. -/
theorem measurable_cutAttachmentGramObservable
    (m : α → Fin D.components → ℝ) (κ : α → Fin r → ℝ) (τ : ℝ)
    (hm : Measurable m) (hκ : Measurable κ) :
    Measurable (fun x => cutAttachmentGramObservable D U (m x) (κ x) τ) := by
  classical
  let f (E : Finset (Fin r)) (x : α) :=
    if (∀ e ∈ E, ∀ f ∈ E, ¬ U e ⊂ U f) ∧
        (∑ v, m x v) / 2 ≤ ∑ v ∈ Finset.univ \ E.biUnion U, m x v then
      originalAttachmentGramNorm D U E (componentIndex D U E) (m x) (κ x)
    else 0
  have hF (E : Finset (Fin r)) : Measurable (f E) := by
    have hMass (v : Fin D.components) : Measurable (fun x => m x v) :=
      (measurable_pi_apply v).comp hm
    have hCenter : MeasurableSet {x : α |
        (∑ v, m x v) / 2 ≤ ∑ v ∈ Finset.univ \ E.biUnion U, m x v} :=
      measurableSet_le ((Finset.measurable_sum _ (fun v _ => hMass v)).div measurable_const)
        (Finset.measurable_sum _ (fun v _ => hMass v))
    have hNonnested : MeasurableSet {x : α | ∀ e ∈ E, ∀ j ∈ E, ¬ U e ⊂ U j} := by
      by_cases he : ∀ e ∈ E, ∀ j ∈ E, ¬ U e ⊂ U j <;> simp [he]
    exact Measurable.ite (hNonnested.inter hCenter)
      (measurable_originalAttachmentGramNorm D U E (componentIndex D U E) m κ hm hκ)
      measurable_const
  let fiber (E : Finset (Fin r)) := {x | retainedEdgesOfMass D U (m x) (κ x) τ = E}
  have hSum : Measurable (fun x => ∑ E : Finset (Fin r), Set.indicator (fiber E) (f E) x) :=
    Finset.measurable_sum _ (fun E _ => (hF E).indicator
      (measurableSet_retainedEdgesOfMass_eq D U m κ τ hm hκ E))
  convert hSum using 1
  funext x
  rw [Finset.sum_eq_single (retainedEdgesOfMass D U (m x) (κ x) τ)]
  · have hx : x ∈ fiber (retainedEdgesOfMass D U (m x) (κ x) τ) := rfl
    rw [Set.indicator_of_mem hx]
    rfl
  · intro E _ hne
    exact Set.indicator_of_notMem (fun he => hne he.symm) _
  · simp

end WP.V5.Stage1.PruningAttachment
