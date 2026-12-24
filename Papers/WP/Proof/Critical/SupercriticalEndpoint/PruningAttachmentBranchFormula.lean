import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningAttachmentGramReindex
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningAttachmentTrace

/-! Compute the exact Gram norm from branch masses and containment of the original sides. -/

noncomputable section
set_option autoImplicit false

open scoped BigOperators

namespace WP.V5.Stage1.PruningAttachment

open Finset WP.External WP.RandomGeometry.PlanarCut
open WP.V5.Stage1.RootLeafIsolation WP.V5.Stage1.NativeRetainedStar
open WP.V5.Stage1.PruningRetainedStarLower WP.V5.Stage1.PruningRetainedGoodEvent
open WP.V5.Stage1.PruningAttachmentDual

open Classical in
/-- The centered attachment from the leaf-side mass fraction to the
central-side mass fraction of a given high edge. An entirely leaf-contained
high side contributes zero to the central fraction. -/
def branchAttachmentCoefficient {r : ℕ} (E : Finset (Fin r))
    (nested : Fin r → Fin r → Prop) (W : Fin r → ℝ) (M₀ : ℝ)
    (f e : Fin r) : ℝ :=
  (if nested e f then W e / W f else if nested f e then 1 else 0) -
    (if ∃ j ∈ E, nested e j then 0 else
      (W e - ∑ j ∈ E.filter (fun j => nested j e), W j) / M₀)

/-- The exact attachment observable with rows directed from the center
to leaves, written solely in terms of the branch data. -/
def branchAttachmentGramNorm {r : ℕ} (E : Finset (Fin r))
    (nested : Fin r → Fin r → Prop) (W κ : Fin r → ℝ) (M₀ : ℝ) : ℝ :=
  let A := scaledAttachmentGram (fun j => κ (selectedEdge E j))
    (fun e : {e : Fin r // e ∉ E} => κ e.val)
    (fun j e => branchAttachmentCoefficient E nested W M₀ (selectedEdge E j) e.val)
  ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖

variable {n r : ℕ} (D : MulticurveCutData n r)
  (U : Fin r → Finset (Fin D.components)) (E : Finset (Fin r))

private theorem leaf_descendant_fraction
    (hside : ∀ e, D.IsSide e (U e)) (root : Fin D.components) (hroot : ∀ e, root ∉ U e)
    (m : Fin D.components → ℝ) (hm : ∀ v, 0 < m v) {e f : Fin r} (hef : e ≠ f) :
    let W := fun j => ∑ v ∈ U j, m v
    componentDescendantMass D U (U f) m e / W f =
      if U e ⊂ U f then W e / W f else if U f ⊂ U e then 1 else 0 := by
  dsimp only
  let W := fun j => ∑ v ∈ U j, m v
  rcases rooted_sides_strict_trichotomy D U hside root hroot hef with hef' | hfe' | hdisj
  · have heq : componentDescendantMass D U (U f) m e = W e := by
      rw [componentDescendantMass, ← Finset.sum_filter]
      congr 1
      ext v
      exact ⟨fun hv => (Finset.mem_filter.mp hv).2,
        fun hv => Finset.mem_filter.mpr ⟨hef'.le hv, hv⟩⟩
    rw [ite_eq_left hef', heq]
  · have heq : componentDescendantMass D U (U f) m e = W f :=
      Finset.sum_congr rfl (fun v hv => by simp [hfe'.le hv])
    have hw : 0 < W f := Finset.sum_pos (fun v _ => hm v) (hside f).1
    rw [ite_eq_right (not_ssubset_of_subset hfe'.le), ite_eq_left hfe', heq, div_self hw.ne']
  · have hnot : ¬ U e ⊂ U f := fun h =>
      let ⟨v, hv⟩ := (hside e).1; (Finset.disjoint_left.mp hdisj) hv (h.le hv)
    have hnot' : ¬ U f ⊂ U e := fun h =>
      let ⟨v, hv⟩ := (hside f).1; (Finset.disjoint_left.mp hdisj) (h.le hv) hv
    have heq : componentDescendantMass D U (U f) m e = 0 :=
      Finset.sum_eq_zero fun v hv => ite_eq_right (fun h => Finset.disjoint_left.mp hdisj h hv)
    rw [ite_eq_right hnot, ite_eq_right hnot', heq, zero_div]

private theorem central_descendant_mass
    (hside : ∀ e, D.IsSide e (U e)) (root : Fin D.components) (hroot : ∀ e, root ∉ U e)
    (hnest : ∀ f ∈ E, ∀ j ∈ E, ¬ U f ⊂ U j)
    (m : Fin D.components → ℝ) (e : {e : Fin r // e ∉ E}) :
    let W := fun j => ∑ v ∈ U j, m v
    let M := Finset.univ \ E.biUnion U
    componentDescendantMass D U M m e.val =
      if ∃ j ∈ E, U e.val ⊂ U j then 0
      else W e.val - ∑ j ∈ E.filter (fun j => U j ⊂ U e.val), W j := by
  classical
  dsimp only
  by_cases hcontain : ∃ j ∈ E, U e.val ⊂ U j
  · rw [ite_eq_left hcontain, componentDescendantMass]
    obtain ⟨j, hj, hej⟩ := hcontain
    apply Finset.sum_eq_zero
    intro v hv
    apply ite_eq_right
    intro hv'
    exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_biUnion.mpr ⟨j, hj, hej.le hv'⟩)
  · rw [ite_eq_right hcontain, componentDescendantMass, ← Finset.sum_filter]
    let S := E.filter (fun j => U j ⊂ U e.val)
    have hU (v : Fin D.components) (hv : v ∈ U e.val) :
        v ∈ E.biUnion U ↔ v ∈ S.biUnion U := by
      constructor
      · intro h
        obtain ⟨j, hj, hvj⟩ := Finset.mem_biUnion.mp h
        have hne : e.val ≠ j := fun he => e.property (he ▸ hj)
        rcases rooted_sides_strict_trichotomy D U hside root hroot hne with hej | hje | hd
        · exact (hcontain ⟨j, hj, hej⟩).elim
        · exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, hje⟩, hvj⟩
        · exact (Finset.disjoint_left.mp hd hv hvj).elim
      · intro h
        obtain ⟨j, hj, hvj⟩ := Finset.mem_biUnion.mp h
        exact Finset.mem_biUnion.mpr ⟨j, (Finset.mem_filter.mp hj).1, hvj⟩
    have heq : (Finset.univ \ E.biUnion U).filter (fun v => v ∈ U e.val) =
        U e.val \ S.biUnion U := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
      exact ⟨fun ⟨h, hv⟩ => ⟨hv, mt (hU v hv).mpr h⟩,
        fun ⟨hv, h⟩ => ⟨mt (hU v hv).mp h, hv⟩⟩
    rw [heq]
    have hsub : S.biUnion U ⊆ U e.val := by
      intro v hv
      obtain ⟨j, hj, hvj⟩ := Finset.mem_biUnion.mp hv
      exact (Finset.mem_filter.mp hj).2.le hvj
    have hdisj := disjoint_retained_sides D U E hside root (fun j _ => hroot j) hnest
    have hInner : (∑ v ∈ S.biUnion U, m v) = ∑ j ∈ S, ∑ v ∈ U j, m v := by
      apply Finset.sum_biUnion
      intro f hf j hj hfj
      exact hdisj f (Finset.mem_filter.mp hf).1 j (Finset.mem_filter.mp hj).1 hfj
    have hSum := Finset.sum_sdiff (f := m) hsub
    rw [hInner] at hSum
    exact eq_sub_of_add_eq hSum

set_option maxHeartbeats 1600000 in
-- The physical Gram unfolds several dependent finite Euclidean spaces.
set_option synthInstance.maxHeartbeats 400000 in
/-- Removing the arbitrary endpoint orientation gives an exact, rather
than trace, formula for the physical Gram norm. All remaining data are
branch masses, conductances and strict side inclusion. -/
theorem originalAttachmentGramNorm_eq_branch_data
    (hside : ∀ e, D.IsSide e (U e)) (root : Fin D.components) (hroot : ∀ e, root ∉ U e)
    (hnest : ∀ f ∈ E, ∀ j ∈ E, ¬ U f ⊂ U j)
    (m : Fin D.components → ℝ) (hm : ∀ v, 0 < m v) (κ : Fin r → ℝ) :
    originalAttachmentGramNorm D U E (componentIndex D U E) m κ =
      branchAttachmentGramNorm E (fun e f => U e ⊂ U f) (fun j => ∑ v ∈ U j, m v) κ
        (∑ v ∈ Finset.univ \ E.biUnion U, m v) := by
  classical
  let J := {e : Fin r // e ∉ E}
  let M := Finset.univ \ E.biUnion U
  let W := fun e => ∑ v ∈ U e, m v
  let M₀ := ∑ v ∈ M, m v
  let C := componentIndex D U E
  let V := fun v => Finset.univ.filter (fun w => C w = C v)
  let s := selectedEdge E
  let v (j : Fin E.card) (i : Fin 2) := D.edgeVertex (s j, i)
  let β (j : Fin E.card) (e : J) :=
    attachmentCoefficient D U (V (v j 1)) m (v j 1) e.val -
      attachmentCoefficient D U (V (v j 0)) m (v j 0) e.val
  let η (j : Fin E.card) := if C (v j 0) = none then (-1 : ℝ) else 1
  let β' (j : Fin E.card) (e : J) :=
    branchAttachmentCoefficient E (fun e f => U e ⊂ U f) W M₀ (s j) e.val
  have hdisj := disjoint_retained_sides D U E hside root (fun j _ => hroot j) hnest
  have hNone (w : Fin D.components) : C w = none ↔ w ∈ M := by
    constructor
    · intro h
      apply Finset.mem_sdiff.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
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
  have hSign (j : Fin E.card) : η j ^ 2 = 1 := by
    dsimp only [η]
    split_ifs <;> norm_num
  have hβ (j : Fin E.card) (e : J) : β j e = η j * β' j e := by
    let A := componentDescendantMass D U (U (s j)) m e.val / W (s j)
    let B := componentDescendantMass D U M m e.val / M₀
    have hne : e.val ≠ s j := fun h => e.property (h ▸ selectedEdge_mem E j)
    have hmem : v j 0 ∈ U e.val ↔ v j 1 ∈ U e.val :=
      side_mem_iff_of_ne D e.val (s j) (U e.val) (hside e.val) hne.symm
    have hData : A - B = β' j e := by
      unfold A B β' branchAttachmentCoefficient
      rw [leaf_descendant_fraction D U hside root hroot m hm hne,
        central_descendant_mass D U E hside root hroot hnest m e]
      split_ifs <;> simp [W]
    rw [← hData]
    obtain ⟨h₀, h₁⟩ | ⟨h₁, h₀⟩ := componentIndex_retained_endpoints D U E hside hdisj j
    · dsimp only [β, attachmentCoefficient, η]
      rw [hV0 _ h₀, hV1 j _ h₁, ite_eq_left h₀]
      change (if v j 1 ∈ U e.val then 1 else 0) - A -
        ((if v j 0 ∈ U e.val then 1 else 0) - B) = -1 * (A - B)
      by_cases h : v j 0 ∈ U e.val
      · simp only [h, hmem.mp h, ite_true]; ring
      · simp only [h, mt hmem.mpr h, ite_false]; ring
    · dsimp only [β, attachmentCoefficient, η]
      have hc : C (v j 0) ≠ none := by
        change componentIndex D U E (D.edgeVertex (selectedEdge E j, 0)) ≠ none
        rw [h₀]
        simp
      rw [hV1 j _ h₀, hV0 _ h₁, ite_eq_right hc]
      change (if v j 1 ∈ U e.val then 1 else 0) - B -
        ((if v j 0 ∈ U e.val then 1 else 0) - A) = 1 * (A - B)
      by_cases h : v j 0 ∈ U e.val
      · simp only [h, hmem.mp h, ite_true]; ring
      · simp only [h, mt hmem.mpr h, ite_false]; ring
  have hRewrite : β = fun j e => η j * (1 : ℝ) * β' j e := by
    funext j e
    simpa only [mul_one] using hβ j e
  change ‖(Matrix.toEuclideanLin (scaledAttachmentGram (fun j => κ (s j))
      (fun e : J => κ e.val) β)).toContinuousLinearMap‖ =
    ‖(Matrix.toEuclideanLin (scaledAttachmentGram (fun j => κ (s j))
      (fun e : J => κ e.val) β')).toContinuousLinearMap‖
  rw [hRewrite]
  have hInvariant := scaledAttachmentGram_opNorm_signed_reindex (Equiv.refl (Fin E.card))
    (Equiv.refl J) η (fun _ => 1) hSign (by simp) (fun i => κ (s i)) (fun e => κ e.val) β'
  simpa only [Function.comp_def, Equiv.refl_apply] using hInvariant

set_option maxHeartbeats 800000 in
-- The two retained and high coordinate subtypes use separate index families.
/-- Relabel the same retained and high branches without changing the observable. -/
theorem branchAttachmentGramNorm_reindex {r r' : ℕ} (E : Finset (Fin r))
    (E' : Finset (Fin r')) (e : Fin r' ≃ Fin r) (hE : ∀ f, f ∈ E' ↔ e f ∈ E)
    (nested : Fin r → Fin r → Prop) (W κ : Fin r → ℝ) (M₀ : ℝ) :
    branchAttachmentGramNorm E' (fun f g => nested (e f) (e g)) (W ∘ e) (κ ∘ e) M₀ =
      branchAttachmentGramNorm E nested W κ M₀ := by
  classical
  let er : Fin E'.card ≃ Fin E.card := E'.equivFin.symm.trans <|
    (e.subtypeEquiv hE).trans E.equivFin
  let eh : {f : Fin r' // f ∉ E'} ≃ {f : Fin r // f ∉ E} :=
    e.subtypeEquiv (fun f => not_congr (hE f))
  have hr (j : Fin E'.card) : selectedEdge E (er j) = e (selectedEdge E' j) := by
    simp [selectedEdge, er]
  have hh (f : {f : Fin r' // f ∉ E'}) : (eh f).val = e f.val := rfl
  have hCoeff (f g : Fin r') :
      branchAttachmentCoefficient E' (fun f g => nested (e f) (e g)) (fun j => W (e j)) M₀ f g =
        branchAttachmentCoefficient E nested W M₀ (e f) (e g) := by
    have hContainer : (∃ j ∈ E', nested (e g) (e j)) ↔ ∃ j ∈ E, nested (e g) j := by
      constructor
      · rintro ⟨j, hj, hg⟩
        exact ⟨e j, (hE j).mp hj, hg⟩
      · rintro ⟨j, hj, hg⟩
        obtain ⟨j, rfl⟩ := e.surjective j
        exact ⟨j, (hE j).mpr hj, hg⟩
    have hSum : (∑ j ∈ E'.filter (fun j => nested (e j) (e g)), W (e j)) =
        ∑ j ∈ E.filter (fun j => nested j (e g)), W j := by
      apply Finset.sum_equiv e
      · simp [hE]
      · intro j _
        rfl
    simp only [branchAttachmentCoefficient, hContainer, hSum]
  let β (i : Fin E.card) (j : {f : Fin r // f ∉ E}) :=
    branchAttachmentCoefficient E nested W M₀ (selectedEdge E i) j.val
  have hReindex := scaledAttachmentGram_opNorm_signed_reindex er eh (fun _ => 1) (fun _ => 1)
    (by simp) (by simp) (fun i => κ (selectedEdge E i)) (fun j => κ j.val) β
  simpa only [branchAttachmentGramNorm, Function.comp_def, one_mul, β, hr, hh, hCoeff]
    using hReindex

end WP.V5.Stage1.PruningAttachment
