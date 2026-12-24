import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningRetainedStarEnergy
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningAttachmentJointEnergy

/-! Decompose the trace of the actual Q.13 Gram operator into the three
types of positive pair terms used in (Q.7). -/

noncomputable section
set_option autoImplicit false

open scoped BigOperators

namespace WP.V5.Stage1.PruningAttachment

open Finset WP.External WP.RandomGeometry.PlanarCut
open WP.V5.Stage1.RootLeafIsolation WP.V5.Stage1.NativeRetainedStar
open WP.V5.Stage1.PruningRetainedStarLower WP.V5.Stage1.PruningRetainedGoodEvent
open WP.V5.Stage1.PruningAttachmentDual

variable {n r : ℕ} (D : MulticurveCutData n r)
  (U : Fin r → Finset (Fin D.components)) (E : Finset (Fin r))

/-- Two distinct sides directed away from the same root are strictly
nested in one order, or disjoint. -/
theorem rooted_sides_strict_trichotomy
    (hside : ∀ e, D.IsSide e (U e)) (root : Fin D.components) (hr : ∀ e, root ∉ U e)
    {e f : Fin r} (hef : e ≠ f) :
    U e ⊂ U f ∨ U f ⊂ U e ∨ Disjoint (U e) (U f) := by
  classical
  by_cases h : Disjoint (U e) (U f)
  · exact Or.inr (Or.inr h)
  obtain ⟨v, hv, hw⟩ := Finset.not_disjoint_iff.mp h
  by_cases hv₀ : D.edgeVertex (f, 0) ∈ U e
  · have hv₁ := (side_mem_iff_of_ne D e f (U e) (hside e) hef.symm).mp hv₀
    have hi : f ∈ D.internalEdges (U e) := mem_filter.mpr ⟨mem_univ _, hv₀, hv₁⟩
    have hsub := side_subset_of_internal_edge D root f e (U f) (U e)
      (hside f) (hside e) (hr f) (hr e) hi
    exact Or.inr (Or.inl (Finset.ssubset_iff_subset_ne.mpr
      ⟨hsub, distinct_sides_ne D f e (U f) (U e) (hside f) (hside e) hef.symm⟩))
  · have hsub : U e ⊆ U f := by
      intro w hw'
      have hp := (hside e).2.2.2.1.2 v hv w hw'
      exact (side_mem_iff_along_avoiding D f (U f) (U e) (hside f)
        (Or.inl hv₀) hp).mp hw
    exact Or.inl (Finset.ssubset_iff_subset_ne.mpr
      ⟨hsub, distinct_sides_ne D e f (U e) (U f) (hside e) (hside f) hef⟩)

private theorem descendant_mass_le_branch
    (m : Fin D.components → ℝ) (hm : ∀ v, 0 ≤ m v)
    (V : Finset (Fin D.components)) (e : Fin r) :
    componentDescendantMass D U V m e ≤ ∑ v ∈ U e, m v := by
  classical
  rw [componentDescendantMass, ← Finset.sum_filter]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ h => (Finset.mem_filter.mp h).2) (fun v _ _ => hm v)

/-- The original joint Gram norm is bounded by the actual leaf,
root-ancestor and root-centering contributions. The normalization of
the centering term uses the actual central mass. -/
theorem originalAttachmentGramNorm_le_pair_trace
    (hside : ∀ e, D.IsSide e (U e))
    (root : Fin D.components) (hroot : ∀ e, root ∉ U e)
    (hnest : ∀ e ∈ E, ∀ f ∈ E, ¬ U e ⊂ U f)
    (m : Fin D.components → ℝ) (hm : ∀ v, 0 < m v)
    (κ : Fin r → ℝ) (hκ : ∀ e, 0 < κ e) :
    let W := fun e => ∑ v ∈ U e, m v
    let M₀ := ∑ v ∈ Finset.univ \ E.biUnion U, m v
    originalAttachmentGramNorm D U E (componentIndex D U E) m κ ≤
      2 * (∑ f ∈ E, ∑ e ∈ Finset.univ \ E,
        (κ f / κ e) * (if U e ⊂ U f then (W e / W f) ^ 2 else 0)) +
      2 * (∑ f ∈ E, ∑ e ∈ Finset.univ \ E,
        (κ f / κ e) * (if U f ⊂ U e then 1 else 0)) +
      2 * (∑ f ∈ E, ∑ e ∈ Finset.univ \ E, (κ f / κ e) * (W e / M₀) ^ 2) := by
  classical
  dsimp only
  let J := {e : Fin r // e ∉ E}
  let M := Finset.univ \ E.biUnion U
  let W := fun e => ∑ v ∈ U e, m v
  let M₀ := ∑ v ∈ M, m v
  let C := componentIndex D U E
  let V := fun v => Finset.univ.filter (fun w => C w = C v)
  let s := selectedEdge E
  let v (f : Fin E.card) (i : Fin 2) := D.edgeVertex (s f, i)
  let β (f : Fin E.card) (e : J) :=
    attachmentCoefficient D U (V (v f 1)) m (v f 1) e.val -
      attachmentCoefficient D U (V (v f 0)) m (v f 0) e.val
  have hrM : root ∈ M := Finset.mem_sdiff.mpr ⟨mem_univ _, by
    simpa only [Finset.mem_biUnion, not_exists, not_and] using fun e (_ : e ∈ E) => hroot e⟩
  have hM₀ : 0 < M₀ := Finset.sum_pos (fun v _ => hm v) ⟨root, hrM⟩
  have hW (f : Fin r) : 0 < W f := Finset.sum_pos (fun v _ => hm v) (hside f).1
  have hdisj := disjoint_retained_sides D U E hside root (fun e _ => hroot e) hnest
  have hNone (w : Fin D.components) : C w = none ↔ w ∈ M := by
    constructor
    · intro h
      apply Finset.mem_sdiff.mpr
      refine ⟨mem_univ _, ?_⟩
      intro hu
      obtain ⟨f, hf, hmem⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨j, rfl⟩ := selectedEdge_surjective E f hf
      have hJ := componentIndex_side D U E hdisj j w hmem
      rw [show C w = componentIndex D U E w from rfl, hJ] at h
      cases h
    · intro h
      exact componentIndex_center D U E w (fun f hf hw =>
        (Finset.mem_sdiff.mp h).2 (Finset.mem_biUnion.mpr ⟨f, hf, hw⟩))
  have hV0 (w : Fin D.components) (hw : C w = none) : V w = M := by
    ext y
    simp only [V, Finset.mem_filter, Finset.mem_univ, true_and, hw, hNone]
  have hV1 (j : Fin E.card) (w : Fin D.components) (hw : C w = some j) :
      V w = U (s j) := by
    ext y
    simp only [V, Finset.mem_filter, Finset.mem_univ, true_and, hw]
    exact componentIndex_eq_some_iff D U E hdisj j y
  have hβ (j : Fin E.card) (e : J) :
      β j e ^ 2 ≤
        2 * (if U e.val ⊂ U (s j) then (W e.val / W (s j)) ^ 2 else 0) +
        2 * (if U (s j) ⊂ U e.val then 1 else 0) +
        2 * (W e.val / M₀) ^ 2 := by
    let A := componentDescendantMass D U (U (s j)) m e.val / W (s j)
    let B := componentDescendantMass D U M m e.val / M₀
    have hne : e.val ≠ s j := fun h => e.property (h ▸ selectedEdge_mem E j)
    have hmem : v j 0 ∈ U e.val ↔ v j 1 ∈ U e.val :=
      side_mem_iff_of_ne D e.val (s j) (U e.val) (hside e.val) hne.symm
    have hβeq : β j e ^ 2 = (A - B) ^ 2 := by
      obtain ⟨h₀, h₁⟩ | ⟨h₁, h₀⟩ := componentIndex_retained_endpoints D U E hside hdisj j
      · dsimp only [β, attachmentCoefficient]
        rw [hV0 _ h₀, hV1 j _ h₁]
        change ((if v j 1 ∈ U e.val then 1 else 0) - A -
          ((if v j 0 ∈ U e.val then 1 else 0) - B)) ^ 2 = _
        by_cases h : v j 0 ∈ U e.val
        · simp only [h, hmem.mp h, ite_true]; ring
        · simp only [h, mt hmem.mpr h, ite_false]; ring
      · dsimp only [β, attachmentCoefficient]
        rw [hV1 j _ h₀, hV0 _ h₁]
        change ((if v j 1 ∈ U e.val then 1 else 0) - B -
          ((if v j 0 ∈ U e.val then 1 else 0) - A)) ^ 2 = _
        by_cases h : v j 0 ∈ U e.val
        · simp only [h, hmem.mp h, ite_true]; ring
        · simp only [h, mt hmem.mpr h, ite_false]; ring
    have hB : B ^ 2 ≤ (W e.val / M₀) ^ 2 := by
      apply pow_le_pow_left₀ _ (div_le_div_of_nonneg_right
        (descendant_mass_le_branch D U m (fun v => (hm v).le) M e.val) hM₀.le)
      apply div_nonneg _ hM₀.le
      apply Finset.sum_nonneg
      intro v _
      split_ifs
      · exact (hm v).le
      · exact le_rfl
    have hA : A ^ 2 =
        (if U e.val ⊂ U (s j) then (W e.val / W (s j)) ^ 2 else 0) +
        (if U (s j) ⊂ U e.val then 1 else 0) := by
      rcases rooted_sides_strict_trichotomy D U hside root hroot hne with hab | hba | hdisj
      · have hnot := not_ssubset_of_subset hab.le
        have hsum : componentDescendantMass D U (U (s j)) m e.val = W e.val := by
          rw [componentDescendantMass, ← Finset.sum_filter]
          congr 1
          ext x
          exact ⟨fun hx => (Finset.mem_filter.mp hx).2, fun hx =>
            Finset.mem_filter.mpr ⟨hab.le hx, hx⟩⟩
        simp [A, hsum, hab, hnot]
      · have hnot := not_ssubset_of_subset hba.le
        have hsum : componentDescendantMass D U (U (s j)) m e.val = W (s j) :=
          Finset.sum_congr rfl (fun x hx => by simp [hba.le hx])
        simp [A, hsum, hba, hnot, (hW (s j)).ne']
      · have hnot : ¬ U e.val ⊂ U (s j) := fun h =>
          let ⟨x, hx⟩ := (hside e.val).1; (Finset.disjoint_left.mp hdisj) hx (h.le hx)
        have hnot' : ¬ U (s j) ⊂ U e.val := fun h =>
          let ⟨x, hx⟩ := (hside (s j)).1; (Finset.disjoint_left.mp hdisj) (h.le hx) hx
        have hsum : componentDescendantMass D U (U (s j)) m e.val = 0 :=
          Finset.sum_eq_zero fun x hx => ite_eq_right (fun h => Finset.disjoint_left.mp hdisj h hx)
        simp [A, hsum, hnot, hnot']
    rw [hβeq]
    nlinarith only [sq_nonneg (A + B), hA, hB]
  let leaf (f e : Fin r) := if U e ⊂ U f then (W e / W f) ^ 2 else 0
  let ancestor (f e : Fin r) : ℝ := if U f ⊂ U e then 1 else 0
  let center (e : Fin r) := (W e / M₀) ^ 2
  obtain ⟨z,hProfile,hRepresentation⟩ := original_attachment_energy_profiles D U E C hside m κ hκ
  have hTrace := representedAttachmentGramNorm_le_energy_trace D U E κ z hκ
  have hDiag (j : Fin E.card) :
      originalAttachmentEnergyPairing D U E κ (z j) (z j) = ∑ e : J, β j e ^ 2 / κ e.val := by
    unfold originalAttachmentEnergyPairing
    apply Finset.sum_congr rfl
    intro e _
    have hProduct : κ e.val * rootedJump D U (z j) e.val = β j e := hProfile j e
    have hJump : rootedJump D U (z j) e.val = β j e / κ e.val :=
      (eq_div_iff (hκ e.val).ne').mpr (by rw [mul_comm,hProduct])
    rw [hProduct,hJump]
    ring
  rw [←hRepresentation] at hTrace
  simp_rw [hDiag] at hTrace
  refine hTrace.trans ?_
  have hSum (j : Fin E.card) :
      κ (s j) * (∑ e : J, β j e ^ 2 / κ e.val) ≤
        ∑ e ∈ Finset.univ \ E, (κ (s j) / κ e) *
          (2 * leaf (s j) e + 2 * ancestor (s j) e + 2 * center e) := by
    rw [Finset.mul_sum, Finset.sum_subtype (p := fun e => e ∉ E) (Finset.univ \ E) (by simp)]
    apply Finset.sum_le_sum
    intro e _
    calc
      _ = (κ (s j) / κ e.val) * β j e ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hβ j e) (div_nonneg (hκ _).le (hκ _).le)
  calc
    _ ≤ ∑ j : Fin E.card, ∑ e ∈ Finset.univ \ E,
        (κ (s j) / κ e) * (2 * leaf (s j) e + 2 * ancestor (s j) e + 2 * center e) :=
      Finset.sum_le_sum fun j _ => hSum j
    _ = ∑ f ∈ E, ∑ e ∈ Finset.univ \ E,
        (κ f / κ e) * (2 * leaf f e + 2 * ancestor f e + 2 * center e) :=
      selectedEdge_sum E (fun f => ∑ e ∈ Finset.univ \ E,
        (κ f / κ e) * (2 * leaf f e + 2 * ancestor f e + 2 * center e))
    _ = _ := by
      have hterm (f e : Fin r) :
          (κ f / κ e) * (2 * leaf f e + 2 * ancestor f e + 2 * center e) =
            2 * ((κ f / κ e) * leaf f e) + 2 * ((κ f / κ e) * ancestor f e) +
              2 * ((κ f / κ e) * center e) := by ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      rfl

end WP.V5.Stage1.PruningAttachment
