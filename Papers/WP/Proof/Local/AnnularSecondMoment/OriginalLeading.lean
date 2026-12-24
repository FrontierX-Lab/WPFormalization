import Papers.WP.Proof.Local.AnnularSecondMoment.OriginalNonleading
import Papers.WP.Proof.Geometry.TwoPlanarCapLeading.PositiveMI

/-! The original ordered two-waist leading cut on the same physical surface
and with the same length variables as the nonleading complement. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

universe u v w z
open Set MeasureTheory
open scoped Classical BigOperators ENNReal UpperHalfPlane MatrixGroups

namespace WP.V5.Local.AnnularVariance
open WP.External WP.External.HyperbolicPacking WP.RandomGeometry WP.Critical
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.AnnularMean WP.V5.RawFibre WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording
open WP.V5.Stage1.TrueCutExpectation WP.V5.Stage1.SimplePairs WP.V5.Stage1.TwoPlanarCaps

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
  (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
  {SB : SourceBundle A hc} (W0 : ClassicalWPSource SB) (S0 : ClassicalBorderedSlices W0)
  {g n : ℕ} (hs : WP.Stable g n)

private theorem star_cut_counts_eq {g n r : ℕ} {k l : Fin r → ℕ}
    {f : PlanarLabelBlocks n r k} {q : PlanarLabelBlocks n r l} (hg : 0 < g)
    (e : (generalPlanarStarCut g n r k f).Isomorphism (generalPlanarStarCut g n r l q)) :
    k = l := by
  let v : Fin (r + 1) ≃ Fin (r + 1) := e.vertexEquiv
  have hroot : v 0 = 0 := by
    by_contra hv
    have h := e.genus_eq (0 : Fin (r + 1))
    change (if v 0 = 0 then g else 0) = g at h
    rw [ite_eq_right hv] at h
    omega
  funext i
  have hflip : e.flip i = false := by
    cases hi : e.flip i
    · rfl
    · have h : v 0 = i.succ := by
        simpa [generalPlanarStarCut, v, hi] using e.edge_eq i 0
      exact (Fin.succ_ne_zero i (h.symm.trans hroot)).elim
  have hleaf : v i.succ = i.succ := by
    simpa [generalPlanarStarCut, v, hflip] using e.edge_eq i 1
  have h := e.boundaryCount_eq i.succ
  change (generalPlanarStarCut g n r k f).boundaryCount i.succ =
    (generalPlanarStarCut g n r l q).boundaryCount (v i.succ) at h
  rw [hleaf, generalPlanarStarCut_leaf_boundaryCount, generalPlanarStarCut_leaf_boundaryCount] at h
  omega

/-- The cusp counts of an actual labelled planar star are invariant under a
cut isomorphism, with one count at every specified physical edge. -/
theorem ordered_star_cut_cusp_counts_eq {g n r : ℕ} {k l : Fin r → ℕ}
    {f : PlanarLabelBlocks n r k} {q : PlanarLabelBlocks n r l} (hg : 0 < g)
    (e : (generalPlanarStarCut g n r k f).Isomorphism (generalPlanarStarCut g n r l q)) :
    k = l :=
  star_cut_counts_eq hg e

private theorem exists_stable_ordered_star (o : T.Orbit g n 2)
    (h : ¬ NonleadingWaistPair g (T.cut o)) :
    ∃ k : CapType n, ∃ p : GeneralPlanarStarOrbit T g n 2 (capCounts k), p.val = o := by
  obtain ⟨k,f,⟨e⟩⟩ := not_not.mp h
  have hupper (i : Fin 2) : k i ≤ n := by
    rw [← f.labelSet_card i]
    simpa using Finset.card_le_univ (f.labelSet i)
  have hlower (i : Fin 2) : 2 ≤ k i := by
    have h := T.cut_stable o (e.vertexEquiv i.succ)
    rw [e.genus_eq, ← e.boundaryCount_eq, generalPlanarStarCut_leaf_boundaryCount] at h
    have hgenus : (generalPlanarStarCut g n 2 k f).genus i.succ = 0 := by
      change (if i.succ = 0 then g else 0) = 0
      exact ite_eq_right (Fin.succ_ne_zero i)
    rw [hgenus] at h
    unfold WP.Stable at h
    omega
  let p : CapType n :=
    ⟨(⟨k 0,Nat.lt_succ_of_le (hupper 0)⟩,⟨k 1,Nat.lt_succ_of_le (hupper 1)⟩),hlower 0,hlower 1⟩
  have hp : capCounts p = k := by
    funext i
    fin_cases i <;> rfl
  refine ⟨p,⟨o,?_⟩,rfl⟩
  rw [hp]
  exact ⟨f,⟨e⟩⟩

/-- The leading term selected by the actual descriptor of the two physical
waists. Both cut edges are ordered and counted once. -/
def originalLeadingWaistPairSum {M : Type*} [AddCommMonoid M]
    (L : ℝ) (q : (Fin 2 → ℝ) → M) (X : G.Moduli g n (fun _ => 0)) : M :=
  ∑ σ : Window (A.model g n X) 2 L,
    if NonleadingWaistPair g (descriptor (A.model g n X) (hc g n X)
      (chosenSourceLift (A.model g n X).surface) (sourceCuspEquiv W0 g n hs X) σ)
    then 0 else q (fun i => (A.model g n X).curves.length (σ.val i))

/-- The two physical strata exhaust every distinct disjoint ordered pair,
including pairs whose complementary cut has a loop or parallel edges. -/
theorem original_waist_pair_sum_partition (L : ℝ) (q : (Fin 2 → ℝ) → ℝ≥0∞)
    (X : G.Moduli g n (fun _ => 0)) :
    originalLeadingWaistPairSum A hc W0 hs L q X +
      originalNonleadingWaistPairSum A hc W0 hs L q X =
      ∑ σ : Window (A.model g n X) 2 L, q (fun i => (A.model g n X).curves.length (σ.val i)) := by
  unfold originalLeadingWaistPairSum originalNonleadingWaistPairSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  let D := descriptor (A.model g n X) (hc g n X)
    (chosenSourceLift (A.model g n X).surface) (sourceCuspEquiv W0 g n hs X) σ
  let value := q (fun i => (A.model g n X).curves.length (σ.val i))
  change (if NonleadingWaistPair g D then 0 else value) +
    (if NonleadingWaistPair g D then value else 0) = value
  split_ifs <;> simp

include MI S0 in
/-- Exact true WP mean of the leading two-annular cut, against every
nonnegative Borel length weight. The native descriptor first partitions every
physical window into its unique original ordered cap sizes and orbit. -/
theorem original_leading_waist_pair_nn_mean (hg : 1 ≤ g)
    (h11 : (g,n) ≠ (1,1)) (h20 : (g,n) ≠ (2,0))
    (L : ℝ) (q : (Fin 2 → ℝ) → ℝ≥0∞) (hq : Measurable q) :
    Measurable (originalLeadingWaistPairSum A hc W0 hs L q) ∧
      (∫⁻ X, originalLeadingWaistPairSum A hc W0 hs L q X ∂wpProbability G g n) =
        ∫⁻ X, weightedSum H T X L q ∂wpProbability G g n := by
  let β := sourceCuspEquiv W0 g n hs
  let O := Σ k : CapType n, GeneralPlanarStarOrbit T g n 2 (capCounts k)
  let b (o : O) := trueShapeLengthSum A hc β (T.cut o.2.val) L q
  have hLaw (o : O) := actual_shape_length_weighted_integral A hc T MI W0 S0 β hs
    (sourceCuspEquiv_labels W0 g n hs) h11 h20 o.2.val L q hq
  have hPartition (X : G.Moduli g n (fun _ => 0)) :
      originalLeadingWaistPairSum A hc W0 hs L q X = ∑ o : O, b o X := by
    unfold originalLeadingWaistPairSum b trueShapeLengthSum
    simp only [tsum_fintype]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro σ _
    let D := descriptor (A.model g n X) (hc g n X) (chosenSourceLift (A.model g n X).surface) (β X) σ
    obtain ⟨o,⟨e⟩,hUnique⟩ := exists_unique_catalogue A T hc X (β X) σ
    by_cases h : NonleadingWaistPair g D
    · rw [ite_eq_left h]
      symm
      apply Finset.sum_eq_zero
      intro p _
      apply ite_eq_right
      rintro ⟨ep⟩
      obtain ⟨f,⟨i⟩⟩ := p.2.property
      exact h ⟨capCounts p.1,f,⟨i.trans ep.symm⟩⟩
    · rw [ite_eq_right h]
      have hStar : ¬ NonleadingWaistPair g (T.cut o) := by
        intro hn
        apply h
        rintro ⟨k,f,⟨i⟩⟩
        exact hn ⟨k,f,⟨i.trans e⟩⟩
      obtain ⟨k,p,hp⟩ := exists_stable_ordered_star T o hStar
      have ep : D.Isomorphism (T.cut p.val) := hp ▸ e
      let p' : O := ⟨k,p⟩
      rw [Finset.sum_eq_single p']
      · exact (ite_eq_left ⟨ep⟩).symm
      · intro t _ ht
        apply ite_eq_right
        rintro ⟨et⟩
        have hov : t.2.val = p.val := (hUnique t.2.val ⟨et⟩).trans hp.symm
        have hcounts := star_cut_counts_eq (by omega : 0 < g)
          ((generalPlanarOrbitLabelIso T t.2).trans (et.symm.trans
            (ep.trans (generalPlanarOrbitLabelIso T p).symm)))
        have htype : t.1 = k := Subtype.ext (Prod.ext
          (Fin.ext (congrFun hcounts 0)) (Fin.ext (congrFun hcounts 1)))
        apply ht
        rcases t with ⟨l,s⟩
        change l = k at htype
        subst l
        exact congrArg (Sigma.mk k) (Subtype.ext hov)
      · simp
  have hLength (o : O) (X : G.Moduli g n (fun _ => 0)) :
      T.orbitSum o.2.val (fun x => cutLengthTest 2 L x * q x) X =
        T.orbitSum o.2.val (pairLengthTest L q) X := by
    unfold MulticurveTopology.orbitSum
    apply tsum_congr
    intro γ
    let x := fun i : Fin 2 => H.length (γ.val i)
    have hx : x ∈ cutLengthBox 2 L ↔ ∀ i, x i ≤ L :=
      ⟨fun h => h.2,fun h => ⟨fun i => (H.length_pos (γ.val i)).le,h⟩⟩
    change cutLengthTest 2 L x * q x = pairLengthTest L q x
    by_cases h : ∀ i, x i ≤ L
    · rw [cutLengthTest,indicator_of_mem (hx.mpr h),one_mul,pairLengthTest,ite_eq_left h]
    · rw [cutLengthTest,indicator_of_notMem (fun hh => h (hx.mp hh)),zero_mul,pairLengthTest,ite_eq_right h]
  have hLegacy (X : G.Moduli g n (fun _ => 0)) :
      weightedSum H T X L q = ∑ o : O, T.orbitSum o.2.val (pairLengthTest L q) X := by
    rw [weightedSum_eq_stars H T hg, Fintype.sum_sigma]
    simp only [generalPlanarStarWindowSum, tsum_fintype]
  rw [show originalLeadingWaistPairSum A hc W0 hs L q =
    (fun X => ∑ o : O, b o X) from funext hPartition]
  refine ⟨Finset.measurable_sum _ (fun o _ => (hLaw o).1),?_⟩
  simp_rw [hLegacy]
  simp only [wpProbability,lintegral_smul_measure]
  congr 1
  rw [lintegral_finsetSum _ (fun o _ => (hLaw o).1),
    lintegral_finsetSum _ (fun o _ => MI.orbitSum_measurable o.2.val _ (pairLengthTest_measurable L q hq))]
  apply Finset.sum_congr rfl
  intro o _
  exact (hLaw o).2.trans (lintegral_congr (hLength o))

include MI S0 in
/-- The original finite two-waist leading moment, with the full double cusp
allocation and one physical length Jacobian per edge. -/
theorem original_leading_waist_pair_cut_density (hg : 3 ≤ g) (hn : 1 ≤ n)
    (L : ℝ) (F : (Fin 2 → ℝ) → ℝ) (hF : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (C : ℝ) (hbound : ∀ x ∈ Icc (0 : Fin 2 → ℝ) (fun _ => L), |F x| ≤ C) :
    (∫⁻ X, originalLeadingWaistPairSum A hc W0 hs L (fun x => ENNReal.ofReal (F x)) X
      ∂wpProbability G g n) =
    ENNReal.ofReal (∫ x in Icc (0 : Fin 2 → ℝ) (fun _ => L),
      F x * cutDensity P g n x * (x 0 * x 1)) := by
  have h11 : (g,n) ≠ (1,1) := fun h => by have he := (Prod.mk.inj h).1; omega
  have h20 : (g,n) ≠ (2,0) := fun h => by have he := (Prod.mk.inj h).1; omega
  rw [(original_leading_waist_pair_nn_mean A hc T MI W0 S0 hs (by omega) h11 h20 L _
    hF.ennreal_ofReal).2]
  exact leading_lintegral_ofReal H T MI hg hn L F hF hF0 C hbound

private theorem ordered_cap_type_impossible (hn : n < 4) {k : CapType n}
    (o : GeneralPlanarStarOrbit T g n 2 (capCounts k)) : False := by
  have h := (generalPlanarOrbitLabel T o).total_le
  rw [Fin.sum_univ_two] at h
  have h0 := capCounts_stable k 0
  have h1 := capCounts_stable k 1
  omega

include T in
/-- There is no leading two-waist cut when fewer than four inherited cusps
are available. Each actual planar cap needs two disjoint cusp labels. -/
theorem original_leading_waist_pair_eq_zero_of_small_cusp_count
    (hn : n < 4) {M : Type*} [AddCommMonoid M] (L : ℝ) (q : (Fin 2 → ℝ) → M)
    (X : G.Moduli g n (fun _ => 0)) : originalLeadingWaistPairSum A hc W0 hs L q X = 0 := by
  unfold originalLeadingWaistPairSum
  apply Finset.sum_eq_zero
  intro σ _
  let β := sourceCuspEquiv W0 g n hs
  let D := descriptor (A.model g n X) (hc g n X) (chosenSourceLift (A.model g n X).surface) (β X) σ
  have h : NonleadingWaistPair g D := by
    rintro ⟨k,f,⟨i⟩⟩
    obtain ⟨o,⟨e⟩,_⟩ := exists_unique_catalogue A T hc X (β X) σ
    have hLead : ¬ NonleadingWaistPair g (T.cut o) := fun h => h ⟨k,f,⟨i.trans e⟩⟩
    obtain ⟨_,p,_⟩ := exists_stable_ordered_star T o hLead
    exact ordered_cap_type_impossible T hn p
  exact ite_eq_left h

include MI S0 in
/-- The exact Borel leading law holds at every stable signature with
positive genus. Both exceptional signatures of ordinary cut integration
have empty leading catalogues. -/
theorem original_leading_waist_pair_nn_mean_all_signatures (hg : 1 ≤ g)
    (L : ℝ) (q : (Fin 2 → ℝ) → ℝ≥0∞) (hq : Measurable q) :
    Measurable (originalLeadingWaistPairSum A hc W0 hs L q) ∧
      (∫⁻ X, originalLeadingWaistPairSum A hc W0 hs L q X ∂wpProbability G g n) =
        ∫⁻ X, weightedSum H T X L q ∂wpProbability G g n := by
  by_cases hn : n < 4
  · have hOld (X : G.Moduli g n (fun _ => 0)) : weightedSum H T X L q = 0 := by
      rw [weightedSum_eq_stars H T hg]
      apply Finset.sum_eq_zero
      intro k _
      unfold generalPlanarStarWindowSum
      rw [tsum_fintype]
      exact Finset.sum_eq_zero (fun p _ => (ordered_cap_type_impossible T hn p).elim)
    rw [show originalLeadingWaistPairSum A hc W0 hs L q = (fun _ => 0) from
      funext (original_leading_waist_pair_eq_zero_of_small_cusp_count A hc T W0 hs hn L q)]
    refine ⟨measurable_const, ?_⟩
    rw [show (fun X : G.Moduli g n (fun _ => 0) => weightedSum H T X L q) =
      (fun _ => 0) from funext hOld]
  · have h11 : (g,n) ≠ (1,1) := fun h => by have e := (Prod.mk.inj h).2; omega
    have h20 : (g,n) ≠ (2,0) := fun h => by have e := (Prod.mk.inj h).2; omega
    exact original_leading_waist_pair_nn_mean A hc T MI W0 S0 hs hg h11 h20 L q hq

end WP.V5.Local.AnnularVariance
