import Papers.WP.Proof.RandomGeometry.V5Dense.NativeCrossoverPairSides
import Papers.WP.Proof.RandomGeometry.V5Dense.NativeCrossoverRecoverStar
import Papers.WP.Proof.RandomGeometry.V5Dense.NativeCrossoverDeletion
import Papers.WP.Proof.RandomGeometry.V5Dense.NativeCrossoverConcentration

/-! Exact finite factorial count of the actual P.4 cap catalogue. The
two possible nesting orders have identical count. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups Classical ENNReal Topology
universe u v w z

namespace WP.V5.DenseCapCount
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicCusps WP.V5.Stage1.CoherentLift WP.Geometry.HyperbolicThin
open WP.V5.DenseGeometry WP.V5.DenseShifts WP.RandomGeometry WP.V5.Stage1.TrueCutRecording

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
  (T : MulticurveTopology.{u,v,w,z} G H) {g n : ℕ}
  (β : ∀ X : G.Moduli g n (fun _=>0), Fin n ≃
    ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)
  (X : G.Moduli g n (fun _=>0))
local notation "C" => NativeCrossoverCandidates A hc T β X
local notation "S" s:max => nativeCrossoverPlanarLabels A hc T β X s

/-- The recorded star sector is precisely the ordered distinct caps
with disjoint original open interiors. -/
theorem native_crossover_disjoint_pair_mem_iff (hg : 1≤g)
    (hL : crossoverCapLength g < 2*epsilon) (q : C × C) :
    q ∈ nativeCrossoverDisjointPairs A hc T β X ↔ q.1 ≠ q.2 ∧
      Disjoint (nativeCrossoverCapChamber A hc T β X q.1) (nativeCrossoverCapChamber A hc T β X q.2) := by
  simp only [nativeCrossoverDisjointPairs,Finset.mem_filter,Finset.mem_offDiag,
    Finset.mem_univ,true_and]
  refine and_congr_right fun hne => ⟨?_,?_⟩
  · exact native_crossover_cap_chambers_disjoint A hc T β X hg hL q.1 q.2 hne
  · intro hDis
    have h := (native_crossover_cap_chambers_disjoint_iff A hc T β X hg hL q.1 q.2 hne).mp hDis
    have h₁ : (S q.1).Nonempty :=
      Finset.card_pos.mp (by rw [native_crossover_planar_labels_card]; omega)
    have h₂ : (S q.2).Nonempty :=
      Finset.card_pos.mp (by rw [native_crossover_planar_labels_card]; omega)
    rintro (hs | hs)
    · obtain ⟨j,hj⟩ := h₁
      exact Finset.disjoint_left.mp h hj ((Finset.ssubset_iff_subset_ne.mp hs).1 hj)
    · obtain ⟨j,hj⟩ := h₂
      exact Finset.disjoint_left.mp h ((Finset.ssubset_iff_subset_ne.mp hs).1 hj) hj

/-- The true finite cap factorial count is the literal disjoint-star
catalogue count plus twice the literal outer--inner nested pair count. -/
theorem native_crossover_factorial_eq_disjoint_add_nested (hg : 1≤g)
    (hL : crossoverCapLength g < 2*epsilon) :
    let Z := Fintype.card C
    Z*(Z-1) = Fintype.card (NativeCrossoverDisjointCandidates A hc T β X) +
      2*(nativeCrossoverNestedPairs A hc T β X).card := by
  intro Z
  let A₀ := (Finset.univ : Finset C).offDiag
  let D := nativeCrossoverDisjointPairs A hc T β X
  let N := nativeCrossoverNestedPairs A hc T β X
  let flip : C × C ↪ C × C := (Equiv.prodComm _ _).toEmbedding
  let R := N.map flip
  have hN (q : C × C) : q ∈ N ↔ S q.2 ⊂ S q.1 := by
    simp only [N,nativeCrossoverNestedPairs,Finset.mem_filter,Finset.mem_univ,true_and]
  have hR (q : C × C) : q ∈ R ↔ S q.1 ⊂ S q.2 := by
    constructor
    · intro h
      obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp h
      exact (hN p).mp hp
    · intro h
      exact Finset.mem_map.mpr ⟨q.swap,(hN q.swap).mpr h,Prod.swap_swap q⟩
  have hOff (q : C × C) : q ∈ A₀ ↔ q.1 ≠ q.2 := by
    simp [A₀,Finset.mem_offDiag]
  have hD (q : C × C) : q ∈ D ↔ q ∈ A₀ ∧ ¬ (S q.1 ⊂ S q.2 ∨ S q.2 ⊂ S q.1) :=
    Finset.mem_filter
  have hNA : N ⊆ A₀ := by
    intro q hq
    refine (hOff q).mpr fun he => ?_
    exact (Finset.ssubset_iff_subset_ne.mp ((hN q).mp hq)).2
      (congrArg (nativeCrossoverPlanarLabels A hc T β X) he.symm)
  have hRA : R ⊆ A₀ := by
    intro q hq
    refine (hOff q).mpr fun he => ?_
    exact (Finset.ssubset_iff_subset_ne.mp ((hR q).mp hq)).2
      (congrArg (nativeCrossoverPlanarLabels A hc T β X) he)
  have hDN : Disjoint D N := by
    apply Finset.disjoint_left.mpr
    intro q hd hn
    exact ((hD q).mp hd).2 (.inr ((hN q).mp hn))
  have hDR : Disjoint D R := by
    apply Finset.disjoint_left.mpr
    intro q hd hr
    exact ((hD q).mp hd).2 (.inl ((hR q).mp hr))
  have hNR : Disjoint N R := by
    apply Finset.disjoint_left.mpr
    intro q hn hr
    exact (not_lt_of_ge (Finset.ssubset_iff_subset_ne.mp ((hN q).mp hn)).1) ((hR q).mp hr)
  have hPartition : A₀ = D ∪ N ∪ R := by
    apply Finset.Subset.antisymm ?_ (Finset.union_subset
      (Finset.union_subset (fun q hq => ((hD q).mp hq).1) hNA) hRA)
    intro q hq
    by_cases h : S q.1 ⊂ S q.2
    · exact Finset.mem_union_right _ ((hR q).mpr h)
    by_cases hk : S q.2 ⊂ S q.1
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ ((hN q).mpr hk))
    exact Finset.mem_union_left _ (Finset.mem_union_left _ ((hD q).mpr ⟨hq,fun hh => hh.elim h hk⟩))
  have hCard : Z*Z-Z = D.card + N.card + N.card := by
    have h := congrArg Finset.card hPartition
    change ((Finset.univ : Finset C).offDiag).card = (D ∪ N ∪ R).card at h
    rw [Finset.offDiag_card,Finset.card_univ,
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hDR,hNR⟩),
      Finset.card_union_of_disjoint hDN,show R.card = N.card from Finset.card_map flip] at h
    exact h
  rw [Nat.mul_sub_left_distrib,Nat.mul_one,hCard,two_mul,←Nat.add_assoc]
  exact congrArg (fun a : ℕ => a+N.card+N.card)
    (native_crossover_disjoint_pairs_card_eq A hc T β X hg hL)


variable {SB : SourceBundle A hc} (W : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W)
  (MI : MirzakhaniIntegration G H T)

include Slices MI in
/-- Exact P.4 factorial expectation on the original WP law, with the
literal finite nested pair count and no auxiliary mark-space error. -/
theorem native_crossover_factorial_lintegral_exact (hg : WP.Stable g n) (hg₁ : 1≤g)
    (hLabels : SourceLabelsAgree A hc β W hg) (h11 : (g,n) ≠ (1,1))
    (h20 : (g,n) ≠ (2,0)) (hL : crossoverCapLength g < 2*epsilon) :
    let Z (X : G.Moduli g n (fun _=>0)) := Fintype.card (NativeCrossoverCandidates A hc T β X)
    let D (X : G.Moduli g n (fun _=>0)) := Fintype.card (NativeCrossoverDisjointCandidates A hc T β X)
    let N (X : G.Moduli g n (fun _=>0)) := (nativeCrossoverNestedPairs A hc T β X).card
    let μ := wpProbability G g n
    Measurable (fun X => (N X:ℝ≥0∞)) ∧
      (∫⁻ X, ((Z X*(Z X-1):ℕ):ℝ≥0∞) ∂μ) =
        (∫⁻ X, (D X:ℝ≥0∞) ∂μ) + 2*(∫⁻ X, (N X:ℝ≥0∞) ∂μ) := by
  intro Z D N μ
  have hz : Measurable (fun X => (Z X:ℝ)) := by
    have h := (native_crossover_cap_count_mean_eq A hc T β W Slices MI hg hg₁ hLabels h11 h20).1
    simpa only [ENNReal.toReal_natCast] using h.ennreal_toReal
  have hd : Measurable (fun X => (D X:ℝ≥0∞)) :=
    (native_crossover_disjoint_count_mean_eq A hc T β W Slices MI hg hLabels h11 h20).1
  have hdR : Measurable (fun X => (D X:ℝ)) := by simpa only [ENNReal.toReal_natCast] using hd.ennreal_toReal
  have hCard (X : G.Moduli g n (fun _=>0)) :
      Z X*(Z X-1) = D X+2*N X :=
    native_crossover_factorial_eq_disjoint_add_nested A hc T β X hg₁ hL
  have hNat (k : ℕ) : ((k * (k-1):ℕ):ℝ) = (k:ℝ)*((k:ℝ)-1) := by
    by_cases h : k=0
    · simp [h]
    · rw [Nat.cast_mul,Nat.cast_sub (by omega : 1≤k),Nat.cast_one]
  let F (X : G.Moduli g n (fun _=>0)) := ((Z X:ℝ)*((Z X:ℝ)-1)-(D X:ℝ))/2
  have hF : Measurable F := (((hz.mul (hz.sub measurable_const)).sub hdR).div_const 2)
  have hNF (X : G.Moduli g n (fun _=>0)) : (N X:ℝ) = F X := by
    have h := congrArg (fun k : ℕ => (k:ℝ)) (hCard X)
    simp only [hNat,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at h
    dsimp only [F]
    linarith only [h]
  have hμN : Measurable (fun X => (N X:ℝ≥0∞)) := by
    have he : (fun X => (N X:ℝ≥0∞)) = fun X => ENNReal.ofReal (F X) := by
      funext X
      rw [←hNF X,ENNReal.ofReal_natCast]
    exact he ▸ hF.ennreal_ofReal
  refine ⟨hμN,?_⟩
  simp_rw [hCard,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  rw [lintegral_add_left hd,lintegral_const_mul _ hμN]


include Slices MI in
/-- The literal outer--inner nested pair count has the P.4 correction
(O(μL²)) on the same original WP sequence as the one-cap count. -/
theorem native_crossover_literal_nested_expectation_le (cusps : ℕ → ℕ)
    (hn : DenseGrowth cusps)
    (labels : ∀ g, ∀ X : G.Moduli g (cusps g) (fun _=>0), Fin (cusps g) ≃
      ParabolicCuspClass (chosenSourceLift (A.model g (cusps g) X).surface).group)
    (c : ℝ) (hcubic₀ : 0<c) (hCubic : Tendsto (fun g => (cusps g:ℝ)/(g:ℝ)^3) atTop (𝓝 c))
    (hLabels : ∀ g (hs : WP.Stable g (cusps g)), SourceLabelsAgree A hc (labels g) W hs) :
    ∃ a : ℝ, 0<a ∧ ∀ᶠ g in atTop,
      let m := ∫ X, (originalCrossoverCapCount H X:ℝ) ∂wpProbability G g (cusps g)
      (∫⁻ X, ((nativeCrossoverNestedPairs A hc T (labels g) X).card:ℝ≥0∞)
        ∂wpProbability G g (cusps g)) ≤
        ENNReal.ofReal (a*m*(crossoverCapLength g)^2) := by
  obtain ⟨a,ha,hA⟩ := native_crossover_nested_expectation_le A hc T W Slices MI cusps labels
    hn c hcubic₀ hCubic hLabels
  refine ⟨a,ha,?_⟩
  have hδ : (0:ℝ) < 2*epsilon := by norm_num [epsilon]
  filter_upwards [hA,eventually_ge_atTop (17:ℕ),
    crossover_cap_length_tendsto_zero.eventually_lt_const hδ] with g hA hg hL
  refine (lintegral_mono (fun X => ?_)).trans hA
  exact (Nat.cast_le (α:=ℝ≥0∞)).mpr (native_crossover_nested_pairs_le A hc T (labels g) X hg hL)

end WP.V5.DenseCapCount
