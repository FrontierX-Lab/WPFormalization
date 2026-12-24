import Papers.WP.Proof.Spectral.Dense.CuspPenalty.OrderedRootedCatalogue

/-! Group the true marked-orbit expectation by full ordered presentations
of the original cuts. A matching of a labelled descriptor to a fixed
original centre fixes the orders, even for repeated cusp-free branches. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped BigOperators Classical ENNReal

namespace WP.V5.DenseGeometry
open WP WP.External WP.Critical
open WP.V5.CompetingCuts

universe u v w z
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
  {g n r h l v₀ w₀ : ℕ} {θ : ℝ}

/-- Every actual ordered cut type, its marked central piece, and all
orders of the three branch lists. -/
def ActualPenaltyPresentations (g n r h l v₀ w₀ : ℕ) (θ : ℝ) :=
  Σ o : T.Orbit g n r, Σ c : PenaltySectorRoots (T.cut o) h l v₀ w₀ θ,
    PenaltyComplementOrdering (T.cut o) c.val

instance : Fintype (ActualPenaltyPresentations T g n r h l v₀ w₀ θ) := by
  unfold ActualPenaltyPresentations PenaltySectorRoots PenaltyComplementOrdering
  infer_instance

variable (hr : 1 ≤ r)

def actualPenaltyPresentationCode (t : ActualPenaltyPresentations T g n r h l v₀ w₀ θ) :
    OrderedRootedCatalogue g n r l v₀ w₀ :=
  OrderedRootedCatalogue.ofActual (T.cut t.1) t.2.1 t.2.2 hr (T.cut_connected t.1) (T.cut_euler t.1)

private theorem catalogue_rooted_match
    {t : ActualPenaltyPresentations T g n r h l v₀ w₀ θ}
    {A : OrderedRootedCatalogue g n r l v₀ w₀} (hA : actualPenaltyPresentationCode T hr t=A) :
    ∃ I : PenaltyRootedMatching (E:=A.cutData h) t.2.1.val (0 : Fin ((l+v₀)+w₀+1)),
      I.val.vertexEquiv = orderedPenaltyVertices (T.cut t.1) t.2.1 t.2.2 := by
  subst A
  exact ⟨⟨OrderedRootedCatalogue.ofActualIsomorphism (T.cut t.1) t.2.1 t.2.2 hr
    (T.cut_connected t.1) (T.cut_euler t.1), ordered_penalty_vertices_root (T.cut t.1) t.2.1 t.2.2⟩,rfl⟩

private def actualMark (t : ActualPenaltyPresentations T g n r h l v₀ w₀ θ) :
    Σ o : T.Orbit g n r, Fin (T.cut o).components := ⟨t.1,t.2.1.val⟩

private theorem catalogue_mark_injective (A : OrderedRootedCatalogue g n r l v₀ w₀) :
    InjOn (actualMark T) {t : ActualPenaltyPresentations T g n r h l v₀ w₀ θ |
      actualPenaltyPresentationCode T hr t=A} := by
  rintro ⟨o,c,s⟩ h₁ ⟨p,d,t⟩ h₂ he
  have ho : o=p := congrArg Sigma.fst he
  subst p
  have hd : c=d := Subtype.ext (eq_of_heq (Sigma.mk.inj he).2)
  subst d
  have hn : Subsingleton (PenaltyRootedMatching (E:=A.cutData h) c.val (0 : Fin ((l+v₀)+w₀+1))) :=
    penalty_rooted_matching_subsingleton hr (T.cut_connected o) c.val _ c.property.2.2.1
  obtain ⟨I,hI⟩ := catalogue_rooted_match T hr h₁
  obtain ⟨J,hJ⟩ := catalogue_rooted_match T hr h₂
  have hV : orderedPenaltyVertices (T.cut o) c s = orderedPenaltyVertices (T.cut o) c t :=
    hI.symm.trans ((congrArg (fun K => K.val.vertexEquiv) (hn.elim I J)).trans hJ)
  rw [ordered_penalty_vertices_injective (T.cut o) c hV]

private def cutIntegral (o : T.Orbit g n r) (F : (Fin r → ℝ) → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ X, T.orbitSum o F X ∂G.wpMeasure g n (fun _ => 0)

private theorem ordered_catalogue_fibre_integral_upper
    (MI : MirzakhaniIntegration G H T) (hst : Stable g n) (h11 : (g,n) ≠ (1,1)) (h20 : (g,n) ≠ (2,0))
    (A : OrderedRootedCatalogue g n r l v₀ w₀) (F : (Fin r → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    (∑ t ∈ Finset.univ.filter (fun t : ActualPenaltyPresentations T g n r h l v₀ w₀ θ =>
        actualPenaltyPresentationCode T hr t=A), cutIntegral T t.1 F) ≤
      ∫⁻ x : Fin r → ℝ in {x | ∀ i, 0 ≤ x i},
        F x * ENNReal.ofReal ((A.cutData h).volumeProduct G x) * ∏ i, ENNReal.ofReal (x i) := by
  let S := Finset.univ.filter (fun t : ActualPenaltyPresentations T g n r h l v₀ w₀ θ =>
    actualPenaltyPresentationCode T hr t=A)
  let E := A.cutData h
  let q : Fin E.components := (0 : Fin ((l+v₀)+w₀+1))
  change (∑ t ∈ S, cutIntegral T t.1 F) ≤ _
  by_cases hS : S.Nonempty
  · obtain ⟨t,ht⟩ := hS
    obtain ⟨I,_⟩ := catalogue_rooted_match T hr (Finset.mem_filter.mp ht).2
    change PenaltyRootedMatching (E:=E) t.2.1.val q at I
    let J := I.val
    have hConn : E.ConnectedWithin Finset.univ := by
      simpa [MulticurveCutData.Isomorphism.vertices] using
        J.connectedWithin Finset.univ (T.cut_connected t.1)
    have hSum : (∑ b : Fin E.components, E.genus b) =
        ∑ b : Fin (T.cut t.1).components, (T.cut t.1).genus b :=
      (Fintype.sum_equiv J.vertexEquiv _ _ (fun b => (J.genus_eq b).symm)).symm
    have hCard : E.components=(T.cut t.1).components := by
      simpa only [Fintype.card_fin] using (Fintype.card_congr J.vertexEquiv).symm
    have hEuler : (∑ b : Fin E.components, E.genus b)+r+1=g+E.components := by
      rw [hSum,hCard]
      exact T.cut_euler t.1
    have hSt (b : Fin E.components) : Stable (E.genus b) (E.boundaryCount b) := by
      obtain ⟨c,rfl⟩ := J.vertexEquiv.surjective b
      rw [J.genus_eq,← J.boundaryCount_eq]
      exact T.cut_stable t.1 c
    rw [← actual_rooted_descriptor_orbit_integral T MI hst h11 h20 hr E q hConn hEuler hSt
      (A.cutData_root h) F hF]
    let weight (a : Σ o : T.Orbit g n r, Fin (T.cut o).components) :=
      if Nonempty (PenaltyRootedMatching (E:=E) a.2 q) then cutIntegral T a.1 F else 0
    change _ ≤ ∑ o : T.Orbit g n r, ∑ c : Fin (T.cut o).components, weight ⟨o,c⟩
    rw [←Fintype.sum_sigma]
    apply Finset.sum_le_sum_of_injOn (actualMark T)
    · intro a ha b hb hab
      exact catalogue_mark_injective T hr A (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 hab
    · exact Finset.subset_univ _
    · intro a ha
      obtain ⟨I,_⟩ := catalogue_rooted_match T hr (Finset.mem_filter.mp ha).2
      change cutIntegral T a.1 F ≤ weight (actualMark T a)
      have hI : Nonempty (PenaltyRootedMatching (E:=E) a.2.1.val q) := ⟨I⟩
      simp only [weight,actualMark,ite_eq_left hI,le_refl]
    · intro a _ _
      exact bot_le
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS,Finset.sum_empty]
    exact bot_le

include hr in
/-- Group the entire actual presentation sum over a catalogue subset
containing the codes of its exact presentions. -/
theorem ordered_penalty_presentations_integral_over
    (MI : MirzakhaniIntegration G H T) (hst : Stable g n) (h11 : (g,n) ≠ (1,1)) (h20 : (g,n) ≠ (2,0))
    (Z : Finset (OrderedRootedCatalogue g n r l v₀ w₀))
    (hZ : ∀ t : ActualPenaltyPresentations T g n r h l v₀ w₀ θ, actualPenaltyPresentationCode T hr t ∈ Z)
    (F : (Fin r → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    (∑ t : ActualPenaltyPresentations T g n r h l v₀ w₀ θ,
      ∫⁻ X, T.orbitSum t.1 F X ∂G.wpMeasure g n (fun _ => 0)) ≤
      ∑ A ∈ Z,
        ∫⁻ x : Fin r → ℝ in {x | ∀ i, 0 ≤ x i},
          F x * ENNReal.ofReal ((A.cutData h).volumeProduct G x) * ∏ i, ENNReal.ofReal (x i) := by
  change (∑ t : ActualPenaltyPresentations T g n r h l v₀ w₀ θ, cutIntegral T t.1 F) ≤ _
  rw [←Finset.sum_fiberwise Finset.univ (actualPenaltyPresentationCode T hr)]
  let weight (A : OrderedRootedCatalogue g n r l v₀ w₀) :=
    ∑ t ∈ Finset.univ.filter (fun t : ActualPenaltyPresentations T g n r h l v₀ w₀ θ =>
      actualPenaltyPresentationCode T hr t=A), cutIntegral T t.1 F
  change (∑ A, weight A) ≤ _
  have hsum : (∑ A ∈ Z, weight A) = ∑ A, weight A := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro A _ hA
    have hFibre : (Finset.univ.filter (fun t : ActualPenaltyPresentations T g n r h l v₀ w₀ θ =>
        actualPenaltyPresentationCode T hr t=A)) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro t _ ht
      exact hA (ht ▸ hZ t)
    change (∑ t ∈ Finset.univ.filter (fun t : ActualPenaltyPresentations T g n r h l v₀ w₀ θ =>
      actualPenaltyPresentationCode T hr t=A), cutIntegral T t.1 F) = 0
    rw [hFibre,Finset.sum_empty]
  rw [← hsum]
  apply Finset.sum_le_sum
  intro A _
  exact ordered_catalogue_fibre_integral_upper (θ:=θ) T hr MI hst h11 h20 A F hF

private theorem sum_actual_penalty_orders (F : (Fin r → ℝ) → ℝ≥0∞) :
    (∑ t : ActualPenaltyPresentations T g n r h l v₀ w₀ θ, cutIntegral T t.1 F) =
      ((l.factorial*v₀.factorial*w₀.factorial : ℕ) : ℝ≥0∞) *
        ∑ o : T.Orbit g n r, (Nat.card (PenaltySectorRoots (T.cut o) h l v₀ w₀ θ) : ℝ≥0∞) *
          cutIntegral T o F := by
  let _ (o : T.Orbit g n r) : Fintype (PenaltySectorRoots (T.cut o) h l v₀ w₀ θ) := by
    unfold PenaltySectorRoots
    infer_instance
  let _ (o : T.Orbit g n r) (c : PenaltySectorRoots (T.cut o) h l v₀ w₀ θ) :
      Fintype (PenaltyComplementOrdering (T.cut o) c.val) := by
    unfold PenaltyComplementOrdering
    infer_instance
  have hc (o : T.Orbit g n r) (c : PenaltySectorRoots (T.cut o) h l v₀ w₀ θ) :
      Fintype.card (PenaltyComplementOrdering (T.cut o) c.val) =
        l.factorial*v₀.factorial*w₀.factorial := by
    rw [← Nat.card_eq_fintype_card,penalty_complement_ordering_card,
      c.property.2.2.2.1,c.property.2.2.2.2.1,c.property.2.2.2.2.2]
  change (∑ t : Σ o : T.Orbit g n r, Σ c : PenaltySectorRoots (T.cut o) h l v₀ w₀ θ,
    PenaltyComplementOrdering (T.cut o) c.val, cutIntegral T t.1 F) = _
  rw [Fintype.sum_sigma,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro o _
  rw [Fintype.sum_sigma]
  simp only [Finset.sum_const,Finset.card_univ,hc,nsmul_eq_mul, ←Nat.card_eq_fintype_card]
  ring

include hr in
/-- The true unordered contribution to R.6 after factoring off all
physical cuff orders and the orders of the three branch lists. -/
theorem unordered_penalty_sector_catalogue_upper (RG : MulticurveRestrictionGeometry G H T)
    (MI : MirzakhaniIntegration G H T) (hst : Stable g n) (h11 : (g,n) ≠ (1,1)) (h20 : (g,n) ≠ (2,0))
    (Z : Finset (OrderedRootedCatalogue g n r l v₀ w₀))
    (hZ : ∀ t : ActualPenaltyPresentations T g n r h l v₀ w₀ θ, actualPenaltyPresentationCode T hr t ∈ Z)
    (L : ℝ) :
    (∫⁻ X, unorderedPenaltySectorCount T (r:=r) h l v₀ w₀ θ L X ∂wpProbability G g n) ≤
      (G.wpMeasure g n (fun _ => 0) univ)⁻¹ * (r.factorial : ℝ≥0∞)⁻¹ *
        (((l.factorial*v₀.factorial*w₀.factorial : ℕ) : ℝ≥0∞)⁻¹ *
          ∑ A ∈ Z,
            ∫⁻ x : Fin r → ℝ in {x | ∀ i, 0 ≤ x i},
              sumLengthTest r L x * ENNReal.ofReal ((A.cutData h).volumeProduct G x) *
                ∏ i, ENNReal.ofReal (x i)) := by
  let M (D : MulticurveCutData n r) := Nat.card (PenaltySectorRoots D h l v₀ w₀ θ)
  have hM {D E : MulticurveCutData n r} (e : Equiv.Perm (Fin r))
      (R : D.Gluing e.toEmbedding E) : M E = M D := penalty_sector_root_card_reindex e R h l v₀ w₀ θ
  change (∫⁻ X, unorderedWeightedCutCount T X M L ∂wpProbability G g n) ≤ _
  rw [unordered_weighted_cut_expectation T RG MI M hM L]
  apply mul_le_mul' le_rfl
  let S : ℝ≥0∞ := (l.factorial*v₀.factorial*w₀.factorial : ℕ)
  have hS : S ≠ 0 := by simp [S,Nat.factorial_ne_zero]
  have hSfinite : S ≠ ⊤ := ENNReal.natCast_ne_top _
  calc
    _ = S⁻¹ * ∑ t : ActualPenaltyPresentations T g n r h l v₀ w₀ θ,
      cutIntegral T t.1 (sumLengthTest r L) := by
        rw [sum_actual_penalty_orders,← mul_assoc,ENNReal.inv_mul_cancel hS hSfinite,one_mul]
        rfl
    _ ≤ _ := mul_le_mul' le_rfl (ordered_penalty_presentations_integral_over T hr MI hst h11 h20 Z hZ
      (sumLengthTest r L) (sumLengthTest_measurable r L))

end WP.V5.DenseGeometry
