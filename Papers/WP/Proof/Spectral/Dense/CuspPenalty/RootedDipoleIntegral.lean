import Papers.WP.Proof.Spectral.Dense.CuspPenalty.RootedStarIntegral
import Papers.WP.Proof.Spectral.Dense.CuspPenalty.UnorderedRootedCount
import Papers.WP.Proof.Critical.SupercriticalCompetingCuts.OrderedDipole

/-! The one-complement sector of Appendix R uses the marked central
component, even when both components have the same topological type. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped Classical BigOperators ENNReal

namespace WP.V5.DenseGeometry
open WP WP.External WP.Critical WP.RandomGeometry WP.V5.CompetingCuts

variable {n r : ℕ}

private def dipoleCuspAssignment (S : Finset (Fin n)) : Fin n → Fin 2 :=
  fun j => if j ∈ S then 0 else 1

/-- One central component, one complementary component, and r parallel
cuffs with the given individual original cusp labels at the centre. -/
def penaltyDipole (r h q : ℕ) (S : Finset (Fin n)) : MulticurveCutData n r :=
  (dipoleSkeleton r).cutData (![h,q]) (dipoleCuspAssignment S)

private theorem dipole_boundary (r h q : ℕ) (S : Finset (Fin n)) :
    (penaltyDipole r h q S).boundaryCount (0 : Fin 2) = S.card + r ∧
      (penaltyDipole r h q S).boundaryCount (1 : Fin 2) = (Finset.univ \ S).card + r := by
  simp only [penaltyDipole,dipole_boundaryCount]
  constructor <;> congr 1
  · rw [cutCuspHistogram_eq_card,Fintype.card_subtype]
    congr 1
    ext j
    simp [dipoleCuspAssignment]
  · rw [cutCuspHistogram_eq_card,Fintype.card_subtype]
    congr 1
    ext j
    simp [dipoleCuspAssignment]

private theorem dipole_connected (r h q : ℕ) (S : Finset (Fin n)) (hr : 0 < r) :
    (penaltyDipole r h q S).ConnectedWithin Finset.univ := by
  refine ⟨⟨(0 : Fin 2),Finset.mem_univ _⟩,fun a _ b _ => ?_⟩
  change Fin 2 at a b
  by_cases he : a=b
  · exact he ▸ Relation.ReflTransGen.refl
  apply Relation.ReflTransGen.single
  refine ⟨Finset.mem_univ _,Finset.mem_univ _,⟨⟨0,hr⟩,?_⟩⟩
  fin_cases a <;> fin_cases b
  · exact (he rfl).elim
  · exact Or.inl ⟨rfl,rfl⟩
  · exact Or.inr ⟨rfl,rfl⟩
  · exact (he rfl).elim

/-- On an actual cut, the fixed-label rooted dipole descriptor requires
exactly the paper's root genus and original central cusp set. Both possible
marked roots are tested in their own right. -/
theorem penalty_rooted_dipole_match_iff {D : MulticurveCutData n r} {g h q : ℕ}
    (hr : 0 < r) (he : h+q+r = g+1)
    (hD : (∑ c, D.genus c)+r+1 = g+D.components)
    (c : Fin D.components) (S : Finset (Fin n)) :
    Nonempty (PenaltyRootedMatching (D:=D) (E:=penaltyDipole r h q S) c (0 : Fin 2)) ↔
      TwoSide D ∧ D.genus c = h ∧ D.cuspSet {c} = S := by
  constructor
  · rintro ⟨I,hI⟩
    have hComponents : D.components=2 := by
      simpa [penaltyDipole,CutSkeleton.cutData] using Fintype.card_congr I.vertexEquiv
    have hSide (i : Fin r) : D.edgeVertex (i,0) ≠ D.edgeVertex (i,1) := by
      intro hh
      have H := congrArg I.vertexEquiv hh
      rw [I.edge_eq,I.edge_eq] at H
      cases hf : I.flip i <;> simp [hf,penaltyDipole,dipoleSkeleton,CutSkeleton.cutData] at H
    refine ⟨⟨hComponents,hSide⟩,?_,?_⟩
    · rw [← I.genus_eq,hI]
      rfl
    · ext j
      simp only [MulticurveCutData.cuspSet,Finset.mem_filter,Finset.mem_univ,true_and,
        Finset.mem_singleton]
      rw [← I.vertexEquiv.injective.eq_iff,I.cusp_eq,hI]
      change dipoleCuspAssignment S j = 0 ↔ j ∈ S
      simp [dipoleCuspAssignment]
  · rintro ⟨htwo,hgen,hcusps⟩
    let R := twoSideRealization D hr htwo
    let A := if R.vertices c = 0 then R else reverseDipoleRealization R
    have hc : A.vertices c=0 := by
      dsimp only [A]
      split_ifs with h
      · exact h
      · change (R.vertices c).rev=0
        have h1 := other_vertex_unique rfl 0 (R.vertices c) 1 (Ne.symm h) (by decide)
        rw [h1]
        rfl
    have hg₀ : A.genus 0=h := by
      change D.genus (A.vertices.symm 0)=h
      rw [← hc,A.vertices.symm_apply_apply]
      exact hgen
    have hg₁ : A.genus 1=q := by
      have hsum := A.genus_sum
      rw [Fin.sum_univ_two,hg₀] at hsum
      have h₂ := htwo.1
      omega
    have hg : A.genus = (![h,q] : Fin 2 → ℕ) := by
      funext j
      fin_cases j
      · exact hg₀
      · exact hg₁
    have hσ : A.cusps = dipoleCuspAssignment S := by
      funext j
      have hj : A.cusps j=0 ↔ j ∈ S := by
        change A.vertices (D.cuspVertex j)=0 ↔ _
        rw [← hc,A.vertices.injective.eq_iff,← hcusps]
        simp [MulticurveCutData.cuspSet]
      by_cases hm : j ∈ S
      · simpa [dipoleCuspAssignment,hm] using hj.mpr hm
      · have h0 := mt hj.mp hm
        have h1 := other_vertex_unique rfl 0 (A.cusps j) 1 (Ne.symm h0) (by decide)
        simpa [dipoleCuspAssignment,hm] using h1
    refine ⟨⟨⟨A.vertices,A.flip,?_,?_,A.edge_eq⟩,hc⟩⟩
    · intro x
      change (![h,q] : Fin 2 → ℕ) (A.vertices x) = D.genus x
      rw [←hg]
      exact A.isomorphism.genus_eq x
    · intro j
      change A.cusps j = dipoleCuspAssignment S j
      rw [hσ]

universe u v w z
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)

/-- Exact ordered WP integral for the physical one-complement slice.
This includes empty cusp sets and equal genera on the two sides. -/
theorem actual_marked_dipole_integral (MI : MirzakhaniIntegration G H T)
    {g h q : ℕ} (hst : Stable g n) (h11 : (g,n) ≠ (1,1)) (h20 : (g,n) ≠ (2,0))
    (hr : 0 < r) (he : h+q+r = g+1) (S : Finset (Fin n))
    (hs : Stable h (S.card+r)) (ht : Stable q ((Finset.univ \ S).card+r))
    (F : (Fin r → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    (∑ o : T.Orbit g n r, ∑ c : Fin (T.cut o).components,
      if TwoSide (T.cut o) ∧ (T.cut o).genus c = h ∧ (T.cut o).cuspSet {c} = S then
        ∫⁻ X, T.orbitSum o F X ∂G.wpMeasure g n (fun _ => 0) else 0) =
      ∫⁻ x : Fin r → ℝ in {x | ∀ i, 0 ≤ x i},
        F x * ENNReal.ofReal ((penaltyDipole r h q S).volumeProduct G x) *
          ∏ i, ENNReal.ofReal (x i) := by
  let E := penaltyDipole r h q S
  have hEuler : (∑ c : Fin E.components, E.genus c)+r+1 = g+E.components := by
    change (∑ c : Fin 2, (![h,q] : Fin 2 → ℕ) c)+r+1=g+2
    simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]
    omega
  have hStable (c : Fin E.components) : Stable (E.genus c) (E.boundaryCount c) := by
    have hb := dipole_boundary r h q S
    change Fin 2 at c
    fin_cases c
    · change Stable h (E.boundaryCount (0 : Fin 2))
      rw [hb.1]
      exact hs
    · change Stable q (E.boundaryCount (1 : Fin 2))
      rw [hb.2]
      exact ht
  have hRoot (i : Fin r) : ∃! j : Fin 2, E.edgeVertex (i,j)=(0 : Fin 2) := by
    change ∃! j : Fin 2, j=0
    exact ⟨0,rfl,fun _ hj=>hj⟩
  rw [← actual_rooted_descriptor_orbit_integral T MI hst h11 h20 hr E (0 : Fin 2)
    (dipole_connected r h q S hr) hEuler hStable hRoot F hF]
  apply Finset.sum_congr rfl
  intro o _
  apply Finset.sum_congr rfl
  intro c _
  rw [penalty_rooted_dipole_match_iff hr he (T.cut_euler o) c S]
  split_ifs <;> rfl

private def markedDipoleRoots (D : MulticurveCutData n r) (h : ℕ) (S : Finset (Fin n)) :
    Finset (Fin D.components) :=
  Finset.univ.filter (fun c => TwoSide D ∧ D.genus c = h ∧ D.cuspSet {c} = S)

private theorem marked_dipole_reindex_card {D E : MulticurveCutData n r}
    (e : Equiv.Perm (Fin r)) (R : D.Gluing e.toEmbedding E) (h : ℕ) (S : Finset (Fin n)) :
    (markedDipoleRoots E h S).card = (markedDipoleRoots D h S).card := by
  let V := reindexPenaltyVertex e R
  have ht : TwoSide E ↔ TwoSide D := by
    refine ⟨?_,full_reindex_twoSide e R⟩
    intro hE
    refine ⟨?_,?_⟩
    · simpa only [Fintype.card_fin,hE.1] using Fintype.card_congr V
    · intro j hj
      obtain ⟨i,rfl⟩ := e.surjective j
      apply hE.2 i
      rw [R.edge_eq i 0, R.edge_eq i 1]
      cases hf : R.flip i
      · simpa [hf] using congrArg R.vertexMap hj
      · simpa [hf] using congrArg R.vertexMap hj.symm
  rw [←Fintype.card_coe,←Fintype.card_coe]
  symm
  refine Fintype.card_congr (V.subtypeEquiv ?_)
  intro c
  simp only [markedDipoleRoots,Finset.mem_filter,Finset.mem_univ,true_and,
    reindexPenaltyVertex_genus e R c,reindexPenaltyVertex_cusps e R c,V,ht]

/-- The actual unordered physical pairs (cuff set, marked centre) for
the one-complement slice, with the original cusp labels at that centre. -/
def unorderedMarkedDipoleCount {g : ℕ} (h : ℕ) (S : Finset (Fin n)) (L : ℝ)
    (X : G.Moduli g n (fun _ => 0)) : ℝ≥0∞ :=
  unorderedWeightedCutCount T (r:=r) X (fun D => (markedDipoleRoots D h S).card) L

/-- Actual one-complement contribution to (R.6), including the
reciprocal of r! for the r parallel cuffs and exactly one given set of
individually named cusps. All central marks remain distinct. -/
theorem unordered_marked_dipole_expectation (RG : MulticurveRestrictionGeometry G H T)
    (MI : MirzakhaniIntegration G H T) {g h q : ℕ} (hst : Stable g n)
    (h11 : (g,n) ≠ (1,1)) (h20 : (g,n) ≠ (2,0)) (hr : 0 < r)
    (he : h+q+r = g+1) (S : Finset (Fin n))
    (hs : Stable h (S.card+r)) (ht : Stable q ((Finset.univ \ S).card+r))
    (L : ℝ) :
    (∫⁻ X, unorderedMarkedDipoleCount T (r:=r) h S L X ∂wpProbability G g n) =
      (G.wpMeasure g n (fun _ => 0) univ)⁻¹ * (r.factorial : ℝ≥0∞)⁻¹ *
        ∫⁻ x : Fin r → ℝ in {x | ∀ i, 0 ≤ x i},
          sumLengthTest r L x * ENNReal.ofReal ((penaltyDipole r h q S).volumeProduct G x) *
            ∏ i, ENNReal.ofReal (x i) := by
  let M (D : MulticurveCutData n r) := (markedDipoleRoots D h S).card
  have hM {D E : MulticurveCutData n r} (e : Equiv.Perm (Fin r))
      (R : D.Gluing e.toEmbedding E) : M E = M D :=
    marked_dipole_reindex_card e R h S
  have hm (o : T.Orbit g n r) : Measurable (T.orbitSum o (sumLengthTest r L)) :=
    MI.orbitSum_measurable o _ (sumLengthTest_measurable r L)
  have hw (o : T.Orbit g n r) : Measurable (fun X =>
      (M (T.cut o) : ℝ≥0∞) * T.orbitSum o (sumLengthTest r L) X) :=
    measurable_const.mul (hm o)
  change (∫⁻ X, unorderedWeightedCutCount T X M L ∂wpProbability G g n) = _
  simp_rw [unordered_weighted_cut_count_eq T _ RG M hM]
  rw [wpProbability,lintegral_smul_measure,smul_eq_mul,lintegral_const_mul _
    (Finset.measurable_sum _ fun o _ => hw o),←mul_assoc,lintegral_finsetSum _ (fun o _ => hw o)]
  rw [← actual_marked_dipole_integral T MI hst h11 h20 hr he S hs ht
    (sumLengthTest r L) (sumLengthTest_measurable r L)]
  congr 1
  apply Finset.sum_congr rfl
  intro o _
  rw [lintegral_const_mul _ (hm o)]
  change ((markedDipoleRoots (T.cut o) h S).card : ℝ≥0∞) * _ = _
  rw [← nsmul_eq_mul,← Finset.sum_const,markedDipoleRoots,Finset.sum_filter]

/-- The exact factorial-weighted physical one-complement slice, summed
over all central cusp labels of size a and bounded by its zero-boundary
WP product. This includes the r=1 and two-parallel-cuff cases. -/
theorem unordered_marked_dipole_sector_upper
    (RG : MulticurveRestrictionGeometry G H T) (MI : MirzakhaniIntegration G H T)
    {g h q : ℕ} (hst : Stable g n) (h11 : (g,n) ≠ (1,1)) (h20 : (g,n) ≠ (2,0))
    (hr : 0 < r) (he : h+q+r = g+1) (a : ℕ)
    (hs : Stable h (a+r)) (ht : Stable q (n-a+r)) (L : ℝ) (hL : 0 ≤ L) :
    (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
      ∫⁻ X, unorderedMarkedDipoleCount T (r:=r) h S L X ∂wpProbability G g n) ≤
      (n.choose a : ℝ≥0∞) *
      ((G.wpMeasure g n (fun _ => 0) univ)⁻¹ * (r.factorial : ℝ≥0∞)⁻¹ *
        ENNReal.ofReal (volumeModel P h (a+r)*volumeModel P q (n-a+r)*
          Real.exp L*L^(2*r)/((2*r).factorial:ℝ))) := by
  calc
    _ ≤ ∑ _S ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
        (G.wpMeasure g n (fun _ => 0) univ)⁻¹ * (r.factorial : ℝ≥0∞)⁻¹ *
          ENNReal.ofReal (volumeModel P h (a+r)*volumeModel P q (n-a+r)*
            Real.exp L*L^(2*r)/((2*r).factorial:ℝ)) := by
      apply Finset.sum_le_sum
      intro S hS
      have hcard : S.card = a := (Finset.mem_powersetCard.mp hS).2
      have hcomp : (Finset.univ \ S).card = n-a := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,Fintype.card_fin,hcard]
      have hs' : Stable h (S.card+r) := by simpa only [hcard] using hs
      have ht' : Stable q ((Finset.univ \ S).card+r) := by simpa only [hcomp] using ht
      rw [unordered_marked_dipole_expectation T RG MI hst h11 h20 hr he S hs' ht' L]
      apply mul_le_mul' le_rfl
      let E := penaltyDipole r h q S
      have hB : E.boundaryCount (0 : Fin 2) = a+r ∧ E.boundaryCount (1 : Fin 2) = n-a+r := by
        simpa only [hcard,hcomp] using dipole_boundary r h q S
      have hSt (c : Fin E.components) : Stable (E.genus c) (E.boundaryCount c) := by
        change Fin 2 at c
        fin_cases c
        · change Stable h (E.boundaryCount (0 : Fin 2))
          rw [hB.1]
          exact hs
        · change Stable q (E.boundaryCount (1 : Fin 2))
          rw [hB.2]
          exact ht
      have hV : cutCuspVolume P E = volumeModel P h (a+r)*volumeModel P q (n-a+r) := by
        unfold cutCuspVolume
        change (∏ c : Fin 2, volumeModel P (E.genus c) (E.boundaryCount c)) = _
        rw [Fin.prod_univ_two,hB.1,hB.2]
        rfl
      exact (actual_cut_simplex_integral_upper G E hSt
        (CutGraphData.boundaryCount_pos E hr (dipole_connected r h q S hr)) hr L hL).trans_eq
          (by rw [hV])
    _ = _ := by
      rw [Finset.sum_const,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

end WP.V5.DenseGeometry
