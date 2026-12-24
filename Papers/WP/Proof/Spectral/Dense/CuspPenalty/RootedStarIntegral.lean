import Papers.WP.Proof.Spectral.Dense.CuspPenalty.OrderedStarIntegral

/-! The orientation quotient in (R.6) can be summed over genuine marked
centres, keeping both possibilities in a two-component cut. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped BigOperators Classical ENNReal

namespace WP.V5.DenseGeometry
open WP WP.External WP.Critical WP.V5.MatchingNormalization

variable {n r : ℕ} {D E : MulticurveCutData n r}

/-- A match of the full original ordered cut with a specified centre. -/
def PenaltyRootedMatching (c : Fin D.components) (d : Fin E.components) :=
  {I : D.Isomorphism E // I.vertexEquiv c = d}

@[instance_reducible] private def rootedMatchingFintype (c : Fin D.components) (d : Fin E.components) :
    Fintype (PenaltyRootedMatching c d) := by
  let _ := isomorphismFintype D E
  unfold PenaltyRootedMatching
  infer_instance

private def allPenaltyRootedMatches (d : Fin E.components) :
    (Σ c : Fin D.components, PenaltyRootedMatching c d) ≃ D.Isomorphism E where
  toFun k := k.2.val
  invFun I := ⟨I.vertexEquiv.symm d, I, I.vertexEquiv.apply_symm_apply _⟩
  left_inv := by
    rintro ⟨c, I, hc⟩
    have he : I.vertexEquiv.symm d = c := I.vertexEquiv.symm_apply_eq.mpr hc.symm
    cases he
    rfl
  right_inv _ := rfl

/-- For an ordered connected star, fixing the marked root fixes the
entire match, including the signed incidences of all parallel cuffs. -/
theorem penalty_rooted_matching_subsingleton (hr : 1 ≤ r)
    (hD : D.ConnectedWithin Finset.univ)
    (c : Fin D.components) (d : Fin E.components)
    (hc : ∀ i : Fin r, ∃! j : Fin 2, D.edgeVertex (i,j) = c) :
    Subsingleton (PenaltyRootedMatching c d) := by
  constructor
  rintro ⟨I,hI⟩ ⟨J,hJ⟩
  have hflip (i : Fin r) : I.flip i = J.flip i := by
    obtain ⟨j,hj,huniq⟩ := hc i
    have hn : j.rev ≠ j := by fin_cases j <;> decide
    have hB : E.edgeVertex (i,if J.flip i then j.rev else j) = d :=
      (J.edge_eq i j).symm.trans (by rw [hj,hJ])
    have h (k : Fin 2) : E.edgeVertex (i,if I.flip i then k.rev else k) = d ↔
        D.edgeVertex (i,k) = c := by
      rw [← I.edge_eq, ← hI, I.vertexEquiv.injective.eq_iff]
    cases hfi : I.flip i <;> cases hfj : J.flip i <;> try rfl
    · exact (hn (huniq _ ((h j.rev).mp (by simpa [hfi,hfj] using hB)))).elim
    · exact (hn (huniq _ ((h j.rev).mp (by simpa [hfi,hfj] using hB)))).elim
  have hv : I.vertexEquiv = J.vertexEquiv := by
    ext a
    obtain ⟨⟨i,j⟩,rfl⟩ := CutGraphData.edgeVertex_surjective D hr hD a
    rw [I.edge_eq,J.edge_eq,hflip]
  have hflips := funext hflip
  apply Subtype.ext
  change I = J
  cases I
  cases J
  cases hv
  cases hflips
  rfl

private theorem penalty_root_source_star (c : Fin D.components) (d : Fin E.components)
    (I : PenaltyRootedMatching c d)
    (hd : ∀ i : Fin r, ∃! j : Fin 2, E.edgeVertex (i,j) = d) :
    ∀ i : Fin r, ∃! j : Fin 2, D.edgeVertex (i,j) = c := by
  rcases I with ⟨I,hI⟩
  intro i
  let s : Fin 2 ≃ Fin 2 := if I.flip i then
    ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩ else Equiv.refl _
  have hs (j : Fin 2) : s j = if I.flip i then j.rev else j := by
    cases h : I.flip i <;> simp [s,h]
  apply (s.existsUnique_congr _).mpr (hd i)
  intro j
  rw [hs, ← I.edge_eq, ← hI, I.vertexEquiv.injective.eq_iff]

universe u v w z
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
  {g : ℕ} (o : T.Orbit g n r) (c : Fin (T.cut o).components)
  (hc : ∀ e : Fin r, ∃! b : Fin 2, (T.cut o).edgeVertex (e,b)=c)
  (s : PenaltyComplementOrdering (T.cut o) c)

private theorem sum_rooted_matches {D E : MulticurveCutData n r}
    (hr : 1 ≤ r) (hD : D.ConnectedWithin Finset.univ)
    (d : Fin E.components) (hd : ∀ i : Fin r, ∃! j : Fin 2, E.edgeVertex (i,j) = d)
    (x : ℝ≥0∞) :
    let _ : Fintype (D.Isomorphism E) := isomorphismFintype D E
    (∑ _ : D.Isomorphism E, x) =
      ∑ c : Fin D.components, if Nonempty (PenaltyRootedMatching c d) then x else 0 := by
  dsimp only
  let _ : Fintype (D.Isomorphism E) := isomorphismFintype D E
  let _ (c : Fin D.components) := rootedMatchingFintype c d
  calc
    _ = ∑ _ : (Σ c : Fin D.components, PenaltyRootedMatching c d), x :=
      (Equiv.sum_comp (allPenaltyRootedMatches (D := D) d) (fun _ => x)).symm
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro c _
      split_ifs with hex
      · let _ := penalty_rooted_matching_subsingleton hr hD c d
          (penalty_root_source_star c d hex.some hd)
        let _ : Unique (PenaltyRootedMatching c d) := uniqueOfSubsingleton hex.some
        simp
      · have : IsEmpty (PenaltyRootedMatching c d) := not_nonempty_iff.mp hex
        simp

/-- Exact actual ordered WP integral for a full stable star with any
specified original marked centre and cusp assignment. -/
theorem actual_rooted_descriptor_orbit_integral (MI : MirzakhaniIntegration G H T)
    (hst : Stable g n) (h11 : (g,n) ≠ (1,1)) (h20 : (g,n) ≠ (2,0))
    (hr : 1 ≤ r) (E : MulticurveCutData n r) (d : Fin E.components)
    (hE : E.ConnectedWithin Finset.univ) (he : (∑ v, E.genus v)+r+1=g+E.components)
    (hs : ∀ i, Stable (E.genus i) (E.boundaryCount i))
    (hd : ∀ i : Fin r, ∃! j : Fin 2, E.edgeVertex (i,j) = d)
    (F : (Fin r → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    (∑ a : T.Orbit g n r, ∑ b : Fin (T.cut a).components,
      if Nonempty (PenaltyRootedMatching b d) then
        ∫⁻ X, T.orbitSum a F X ∂G.wpMeasure g n (fun _ => 0) else 0) =
      ∫⁻ x : Fin r → ℝ in {x | ∀ i, 0 ≤ x i},
        F x * ENNReal.ofReal (E.volumeProduct G x) * ∏ i, ENNReal.ofReal (x i) := by
  rw [← actual_descriptor_orbit_integral T MI hst h11 h20 E hE he hs F hF]
  apply Finset.sum_congr rfl
  intro a _
  exact (sum_rooted_matches hr (T.cut_connected a) d hd _).symm

/-- The original ordered star integral, with each matching marked centre
counted once. The full signed orientation quotient remains in the
Mirzakhani integral. Both centres of a symmetric cut survive. -/
theorem actual_ordered_penalty_rooted_integral (MI : MirzakhaniIntegration G H T)
    (hst : Stable g n) (h11 : (g,n) ≠ (1,1)) (h20 : (g,n) ≠ (2,0))
    (hr : 1 ≤ r) (F : (Fin r → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    let E := orderedPenaltyStar (T.cut o) c hc s
    let d := (orderedPenaltyStarIsomorphism (T.cut o) c hc s).vertexEquiv c
    (∑ a : T.Orbit g n r, ∑ b : Fin (T.cut a).components,
      if Nonempty (PenaltyRootedMatching b d) then
        ∫⁻ X, T.orbitSum a F X ∂G.wpMeasure g n (fun _ => 0) else 0) =
      ∫⁻ x : Fin r → ℝ in {x | ∀ i, 0 ≤ x i},
        F x * ENNReal.ofReal (E.volumeProduct G x) * ∏ i, ENNReal.ofReal (x i) := by
  dsimp only
  let E := orderedPenaltyStar (T.cut o) c hc s
  let I := orderedPenaltyStarIsomorphism (T.cut o) c hc s
  let d := I.vertexEquiv c
  have hd (i : Fin r) : ∃! j : Fin 2, E.edgeVertex (i,j) = d := by
    let f : Fin 2 ≃ Fin 2 := if I.flip i then
      ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩ else Equiv.refl _
    have hf (j : Fin 2) : f j = if I.flip i then j.rev else j := by
      cases he : I.flip i <;> simp [f,he]
    apply (f.existsUnique_congr _).mp (hc i)
    intro j
    rw [hf, ← I.edge_eq, I.vertexEquiv.injective.eq_iff]
  rw [← actual_ordered_penalty_star_orbit_integral T o c hc s MI hst h11 h20 F hF]
  apply Finset.sum_congr rfl
  intro a _
  exact (sum_rooted_matches hr (T.cut_connected a) d hd _).symm

end WP.V5.DenseGeometry
