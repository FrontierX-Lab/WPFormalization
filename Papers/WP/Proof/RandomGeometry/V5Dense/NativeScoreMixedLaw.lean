import Papers.WP.Proof.Local.ActualSourceCuspLabels
import Papers.WP.Proof.RandomGeometry.V5Dense.NativeScoreMixedMoment
import Papers.WP.Proof.RandomGeometry.V5Dense.NativeScoreCapShapeMoment
import Papers.WP.Proof.RandomGeometry.V5Dense.NativeScoreCapPoisson
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningDenseSpectrumP1

/-! Joint rectangular counts for the actual native planar-cap family. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2700000

open Filter Set MeasureTheory
open scoped ENNReal NNReal UpperHalfPlane MatrixGroups Classical BigOperators Topology
universe u v w z

namespace WP.V5.DenseCapCount
open WP WP.External WP.External.HyperbolicPacking WP.Probability WP.RandomGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicThin
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording
open WP.V5.EndpointWaists WP.V5.DenseGeometry WP.V5.DenseShifts WP.V5.DenseScales WP.V5.DenseAllrCutCode
open ProbabilityTheory WP.V5.SourceCuspLabels

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
  (T : MulticurveTopology.{u,v,w,z} G H) {g n d : ℕ}
  (β : ∀ X : G.Moduli g n (fun _ => 0), Fin n ≃
    ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)
  (t₀ a₀ b₀ : ℝ) (s t a b : Fin d → ℝ) (X : G.Moduli g n (fun _ => 0))

local notation "Caps" => NativeScoreCapCandidates A hc T β X t₀ (Ioc a₀ b₀)
local notation "Tests" => capRectangleNativeLengthTests (P:=P) (g:=g) (n:=n) s t a b
local notation "len" c:max => (A.model g n X).curves.length (c.2.2.val.val 0)
local notation "cusps" c:max => (c.1.val+2)

/-- The native candidates in each rectangle of the original score and
mark coordinates, on one finite source catalogue. -/
def nativeScoreRectangleCatalog (i : Fin d) : Finset Caps :=
  Finset.univ.filter (fun c => len c ∈ Tests i (cusps c))

/-- The actual compact-window count with its original waist multiplicity. -/
def nativeScoreRectangleCount (i : Fin d) : ℕ :=
  (nativeScoreRectangleCatalog A hc T β t₀ a₀ b₀ s t a b X i).card

/-- The identical finite rectangle count on the supplied coherent lift
of the original sample. -/
def nativeScoreRectangleCountAtLift
    (L : SL2Lift (sourceDeck (A.model g n X).surface))
    (labels : Fin n ≃ ParabolicCuspClass L.group) (i : Fin d) : ℕ :=
  ((Finset.univ : Finset (NativeScoreCapCandidatesAtLift A hc T X t₀ (Ioc a₀ b₀) L labels)).filter
    (fun c => (A.model g n X).curves.length (c.2.2.val.val 0) ∈ Tests i (c.1.val + 2))).card

private theorem mem_native_score_rectangle_catalog (hg : 1 ≤ g) (hn : 2 ≤ n)
    (i : Fin d) (c : Caps) :
    c ∈ nativeScoreRectangleCatalog A hc T β t₀ a₀ b₀ s t a b X i ↔
      (capScore P g n (cusps c) (len c),capMark g n (cusps c)) ∈
        Ioc (s i) (t i) ×ˢ Ioc (a i) (b i) := by
  simp only [nativeScoreRectangleCatalog,Finset.mem_filter,Finset.mem_univ,true_and,
    capRectangleNativeLengthTests,mem_prod]
  by_cases hMark : capMark g n (cusps c) ∈ Ioc (a i) (b i)
  · simp only [hMark,ite_true,and_true,mem_Ioc,←not_le,
      capScore_le_iff_length_le P hg hn (by omega : 2 ≤ cusps c)]
  · simp only [hMark,ite_false,mem_empty_iff_false,and_false]

private theorem native_mixed_factorial_eq_filtered_tuple_card (hg : 1 ≤ g) (hn : 2 ≤ n)
    (hdis : Pairwise (fun i j => Disjoint
      (Ioc (s i) (t i) ×ˢ Ioc (a i) (b i)) (Ioc (s j) (t j) ×ˢ Ioc (a j) (b j))))
    (α : Fin d → ℕ) (r : ℕ) (e : (Σ i, Fin (α i)) ≃ Fin r) :
    let f (u : Fin r) := (e.symm u).1
    (∏ i, (nativeScoreRectangleCount A hc T β t₀ a₀ b₀ s t a b X i).descFactorial (α i)) =
      Fintype.card (NativeFilteredScoreTuples A hc T β X t₀ a₀ b₀
        (capRectangleNativeLengthTests (P:=P) (g:=g) (n:=n) (s ∘ f) (t ∘ f) (a ∘ f) (b ∘ f))) := by
  intro f
  let C (i : Fin d) := nativeScoreRectangleCatalog A hc T β t₀ a₀ b₀ s t a b X i
  let scan (u : Fin r) := capRectangleNativeLengthTests (P:=P) (g:=g) (n:=n)
    (s ∘ f) (t ∘ f) (a ∘ f) (b ∘ f) u
  have hcD : Pairwise (fun i j => Disjoint (C i) (C j)) := by
    intro i j hij
    apply Finset.disjoint_left.mpr
    intro c hi hj
    have hI := (mem_native_score_rectangle_catalog A hc T β t₀ a₀ b₀ s t a b X hg hn i c).1 hi
    have hJ := (mem_native_score_rectangle_catalog A hc T β t₀ a₀ b₀ s t a b X hg hn j c).1 hj
    exact Set.disjoint_left.mp (hdis hij) hI hJ
  have hScan (u : Fin r) (c : Caps) : len c ∈ scan u (cusps c) ↔ c ∈ C (f u) := by
    simp only [scan,C,nativeScoreRectangleCatalog,Finset.mem_filter,Finset.mem_univ,true_and,
      capRectangleNativeLengthTests,Function.comp_apply]
  let E : NativeFilteredScoreTuples A hc T β X t₀ a₀ b₀ scan ≃ CatalogTuple C α :=
    { toFun := fun q => ⟨q.val ∘ e, q.val.injective.comp e.injective,fun i => by
        have h := (hScan (e i) (q.val (e i))).1 (q.property (e i))
        simpa only [f,Equiv.symm_apply_apply,Function.comp_apply] using h⟩
      invFun := fun q => ⟨⟨q.val ∘ e.symm,q.property.1.comp e.symm.injective⟩,
        fun i => (hScan i (q.val (e.symm i))).2 (q.property.2 (e.symm i))⟩
      left_inv := by
        intro q
        apply Subtype.ext
        apply Function.Embedding.ext
        intro i
        exact congrArg q.val (e.apply_symm_apply i)
      right_inv := by
        intro q
        apply Subtype.ext
        funext i
        exact congrArg q.val (e.symm_apply_apply i) }
  rw [←Nat.card_eq_fintype_card,Nat.card_congr E,catalogTuple_card C α hcD]
  rfl

private theorem native_single_rectangle_tuple_card
    (j : Fin d) :
    Fintype.card (NativeFilteredScoreTuples A hc T β X t₀ a₀ b₀
      (capRectangleNativeLengthTests (P:=P) (g:=g) (n:=n) (fun _ : Fin 1 => s j)
        (fun _ => t j) (fun _ => a j) (fun _ => b j))) =
      nativeScoreRectangleCount A hc T β t₀ a₀ b₀ s t a b X j := by
  let Wt := capRectangleNativeLengthTests (P:=P) (g:=g) (n:=n) (fun _ : Fin 1 => s j)
    (fun _ => t j) (fun _ => a j) (fun _ => b j)
  let C := nativeScoreRectangleCatalog A hc T β t₀ a₀ b₀ s t a b X j
  let E : NativeFilteredScoreTuples A hc T β X t₀ a₀ b₀ Wt ≃ ↥C :=
    { toFun := fun q => ⟨q.val 0,Finset.mem_filter.mpr ⟨Finset.mem_univ _,q.property 0⟩⟩
      invFun := fun c => ⟨⟨fun _ => c.val,Function.injective_of_subsingleton _⟩,
        fun _ => (Finset.mem_filter.mp c.property).2⟩
      left_inv := by
        intro q
        apply Subtype.ext
        apply Function.Embedding.ext
        intro i
        rw [Fin.eq_zero i]
        rfl
      right_inv := by intro c; rfl }
  exact (Fintype.card_congr E).trans (Fintype.card_coe C)

variable {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W₀)
  (MI : MirzakhaniIntegration G H T) (Col : CollarGeometry G H T)

include Slices MI Col in
/-- The same actual native planar-cap family has the joint independent
Poisson counts on disjoint rectangles of Lemma 18.2. The cutoff used to
enumerate the finite reference list is chosen jointly for the given
rectangles; all individual score and mark intervals remain unchanged. -/
theorem original_native_marked_rectangle_count_law (ng : ℕ → ℕ) (hng : DenseGrowth ng)
    (hsub : Tendsto (fun g => (ng g:ℝ)/(g:ℝ)^3) atTop (𝓝 0))
    (βs : ∀ g, ∀ X : G.Moduli g (ng g) (fun _ => 0), Fin (ng g) ≃
      ParabolicCuspClass (chosenAmbientWPLift W₀ g (ng g) X).group)
    (hLabels : ∀ g (hs : WP.Stable g (ng g)), SourceLabelsAgreeAtLift A hc W₀ (chosenAmbientWPLift W₀ g (ng g)) (βs g) hs)
    (s t : Fin d → ℝ≥0) (a b : Fin d → ℝ) (hst : ∀ i, s i ≤ t i)
    (ha : ∀ i, 0 < a i) (hab : ∀ i, a i < b i)
    (hdis : Pairwise (fun i j => Disjoint
      (Ioc (s i:ℝ) (t i:ℝ) ×ˢ Ioc (a i) (b i)) (Ioc (s j:ℝ) (t j:ℝ) ×ˢ Ioc (a j) (b j)))) :
    let T₀ : ℝ := ∑ i, (t i:ℝ)
    let B₀ : ℝ := ∑ i, b i
    LawConverges (fun g => wpProbability G g (ng g))
      (fun g (X : G.Moduli g (ng g) (fun _ => 0)) =>
        nativeScoreRectangleCountAtLift A hc T T₀ 0 B₀ (fun i => (s i:ℝ)) (fun i => (t i:ℝ))
          a b X (chosenAmbientWPLift W₀ g (ng g) X) (βs g X))
      (productPoissonMeasure (fun i => Real.toNNReal (((t i:ℝ)^2-(s i:ℝ)^2)*
        (capMarkGammaLaw : Measure ℝ).real (Ioc (a i) (b i))))) id := by
  intro T₀ B₀
  change LawConverges (fun g => wpProbability G g (ng g))
    (fun g X => nativeScoreRectangleCount A hc T (βs g) T₀ 0 B₀
      (fun i => (s i:ℝ)) (fun i => (t i:ℝ)) a b X) _ _
  let p (i : Fin d) := ((t i:ℝ)^2-(s i:ℝ)^2)*(capMarkGammaLaw : Measure ℝ).real (Ioc (a i) (b i))
  let L (g : ℕ) := T₀*B₀/(denseEpsilon g (ng g)*denseS P g (ng g))
  have hL : Tendsto L atTop (𝓝 0) := subcubic_physical_waist_zero P ng hng hsub T₀ B₀
  have htUpper (i : Fin d) : (t i:ℝ) ≤ T₀ :=
    Finset.single_le_sum (fun j _ => (t j).property) (Finset.mem_univ i)
  have hbUpper (i : Fin d) : b i ≤ B₀ :=
    Finset.single_le_sum (fun j _ => ((ha j).trans (hab j)).le) (Finset.mem_univ i)
  have ht₀ : 0 ≤ T₀ := Finset.sum_nonneg (fun i _ => (t i).property)
  have hWindow (i : Fin d) : Ioc (a i) (b i) ⊆ Ioc 0 B₀ := Ioc_subset_Ioc (ha i).le (hbUpper i)
  have hp (i : Fin d) : 0 ≤ p i :=
    mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (s i).property (NNReal.coe_le_coe.mpr (hst i)) 2))
      ENNReal.toReal_nonneg
  have hHalf : 0 < 2*epsilon := by norm_num [epsilon]
  have hCollar : 0 < 2*Real.arsinh 1 := mul_pos (by norm_num) (Real.arsinh_pos_iff.mpr one_pos)
  have hProb := WP.Spectral.wpProbability_eventually_probability P G ng
    ((dense_cusps_tendsto ng hng).eventually_ge_atTop 1)
  have hBounds (g : ℕ) (hg : 2 ≤ g) (hn : 2 ≤ ng g)
      (j : ↥(capScoreMarkIndices g (ng g) (Ioc 0 B₀))) :
      capScoreRadius P g (ng g) (j.val+2) T₀ ≤ L g := by
    have hD := dense_parameters_positive P g (ng g) (by omega) hn
    have hM : capMark g (ng g) (j.val+2) ≤ B₀ := by
      have hj := j.property
      simp only [capScoreMarkIndices,Finset.mem_filter] at hj
      exact hj.2.2
    have hρ : capScoreRadius P g (ng g) (j.val+2) T₀ =
        T₀*capMark g (ng g) (j.val+2)/(denseEpsilon g (ng g)*denseS P g (ng g)) := by
      unfold capScoreRadius capMark
      field_simp [hD.2.1.ne',hD.2.2.2.2.ne']
    rw [hρ]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM ht₀)
      (mul_pos hD.2.1 hD.2.2.2.2).le
  have hLen (g : ℕ) (hg : 2 ≤ g) (hn : 2 ≤ ng g)
      (Y : G.Moduli g (ng g) (fun _ => 0)) (c : NativeScoreCapCandidates A hc T (βs g) Y T₀ (Ioc 0 B₀)) :
      (A.model g (ng g) Y).curves.length (c.2.2.val.val 0) ≤ L g :=
    (c.2.2.val.property.2.2.2 0).trans (hBounds g hg hn c.1)
  have hBox (g : ℕ) (hg : 2 ≤ g) (hn : 2 ≤ ng g) {r : ℕ}
      (j : CapStarAllocation g (ng g) r (fun _ => 0) (fun _ => B₀)) (i : Fin r) :
      capStarScoreWindow P g (ng g) r (fun i => (j i).val) (fun _ => 0) (fun _ => T₀) i ⊆
        Icc 0 (L g) := by
    intro x hx
    exact ⟨by simpa only [capScoreRadius,zero_mul,zero_div] using hx.1.le,hx.2.trans (hBounds g hg hn (j i))⟩
  apply factorial_moments_poisson_from_mixed_moments _ _ hProb
  · filter_upwards [eventually_ge_atTop (2:ℕ),(dense_cusps_tendsto ng hng).eventually_ge_atTop 2,
      hL.eventually_lt_const hHalf,hL.eventually_lt_const hCollar] with g hg hn hW hW'
    refine (Measurable.of_eval (fun i => ?_)).aemeasurable
    have hm := (native_score_mixed_rectangle_tuple_moment_eq A hc T (βs g) W₀ Slices MI T₀ 0 B₀
      (fun _ : Fin 1 => (s i:ℝ)) (fun _ => (t i:ℝ)) (fun _ => a i) (fun _ => b i)
      Col hg hn (hLabels g _) (L g) hW hW' (hLen g hg hn) (hBox g hg hn)
      (fun _ => (s i).property) (fun _ => htUpper i) (fun _ => hWindow i)).1
    have he : (fun Y : G.Moduli g (ng g) (fun _ => 0) =>
      Fintype.card (NativeFilteredScoreTuples A hc T (βs g) Y T₀ 0 B₀
        (capRectangleNativeLengthTests (P:=P) (g:=g) (n:=ng g) (fun _ : Fin 1 => (s i:ℝ))
          (fun _ => (t i:ℝ)) (fun _ => a i) (fun _ => b i)))) =
        fun Y => nativeScoreRectangleCount A hc T (βs g) T₀ 0 B₀
          (fun j => (s j:ℝ)) (fun j => (t j:ℝ)) a b Y i :=
      funext (fun Y => native_single_rectangle_tuple_card A hc T (βs g) T₀ 0 B₀
        (fun j => (s j:ℝ)) (fun j => (t j:ℝ)) a b Y i)
    exact he ▸ hm
  · intro α
    cases hR : (∑ i, α i) with
    | zero =>
        have hzero (i : Fin d) : α i = 0 := Nat.eq_zero_of_le_zero
          ((Finset.single_le_sum (f:=α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq hR)
        simp only [hzero,Nat.descFactorial_zero,Nat.cast_one,Finset.prod_const_one,pow_zero]
        apply (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ≥0∞)) atTop (𝓝 1)).congr'
        filter_upwards [hProb] with g hμ
        let : IsProbabilityMeasure (wpProbability G g (ng g)) := hμ
        simp
    | succ r =>
        let e := (mixedSlotsEquiv α).trans (finCongr hR)
        let j (i : Fin (r+1)) := (e.symm i).1
        let s' : Fin (r+1) → ℝ := fun i => s (j i)
        let t' : Fin (r+1) → ℝ := fun i => t (j i)
        let a' := a ∘ j
        let b' := b ∘ j
        have hs' (i : Fin (r+1)) : 0 ≤ s' i := (s (j i)).property
        have hst' (i : Fin (r+1)) : s' i ≤ t' i := NNReal.coe_le_coe.mpr (hst (j i))
        obtain ⟨i₀,_,hi₀⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin (r+1))) a' Finset.univ_nonempty
        have hb₀ : 0 ≤ B₀ := Finset.sum_nonneg (fun i _ => ((ha i).trans (hab i)).le)
        let Rem (g : ℕ) : ℝ≥0∞ :=
          if hg : 1 ≤ g then
            ∫⁻ X, ∑ q : RootedCutShape (r+1),
              nativeCapRemainderShapeCount A hc T W₀ (βs g) hg q s' t' a' b' (L g) X
              ∂wpProbability G g (ng g)
          else 0
        obtain ⟨D,_,hRem⟩ := original_native_cap_remainder_mean_uniform_le A hc T W₀ Slices MI
          ng βs Col hng hsub hLabels (r+1) T₀ B₀ (a' i₀) ht₀ hb₀ (ha (j i₀))
        have hRemRate := ENNReal.tendsto_ofReal ((subcubic_denseEta_tendsto_zero P ng hng hsub).const_mul D)
        simp only [mul_zero,ENNReal.ofReal_zero] at hRemRate
        have hRemLim : Tendsto Rem atTop (𝓝 0) := by
          apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hRemRate
            (Eventually.of_forall fun _ => zero_le) ?_
          filter_upwards [hRem,eventually_ge_atTop (1:ℕ)] with g hRem hg
          rw [show Rem g = _ from dite_eq_left hg]
          exact (hRem hg s' t' a' b' hs' (fun i => htUpper (j i)) (fun i => hbUpper (j i))
            (fun i => hi₀ i (Finset.mem_univ i))).2.2
        have hStar := original_ordered_disjoint_cap_factorial_block_tendsto T MI ng hng hsub r
          s' t' a' b' hs' hst' (fun i => (ha (j i)).le) (fun i => hab (j i))
        have hDec := subcubic_cap_rectangle_moment_decomposition H T Col MI ng hng hsub
          T₀ B₀ s' t' a' b' hs' hst' (fun i => htUpper (j i)) (fun i => hbUpper (j i))
        have hLim := (ENNReal.tendsto_ofReal hStar).add hRemLim
        rw [add_zero] at hLim
        change Tendsto _ atTop (𝓝 (ENNReal.ofReal (∏ i, p (j i)))) at hLim
        rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ => hp _),
          mixedSlots_prod α (r+1) e (fun i => ENNReal.ofReal (p i))] at hLim
        change Tendsto _ atTop (𝓝 (∏ i, ENNReal.ofReal (p i) ^ α i))
        apply hLim.congr'
        filter_upwards [hDec,hRem,eventually_ge_atTop (2:ℕ),(dense_cusps_tendsto ng hng).eventually_ge_atTop 2,
          hL.eventually_lt_const hHalf,hL.eventually_lt_const hCollar] with g hD hRem hg hn hW hW'
        have hg₁ : 1 ≤ g := by omega
        have hRemEq : Rem g = ENNReal.ofReal (remainderCapRectangleMoment H T g (ng g) (r+1) s' t' a' b') := by
          rw [show Rem g = _ from dite_eq_left hg₁]
          exact (hRem hg₁ s' t' a' b' hs' (fun i => htUpper (j i)) (fun i => hbUpper (j i))
            (fun i => hi₀ i (Finset.mem_univ i))).2.1
        have hStarPos : 0 ≤ disjointCapRectangleMoment T g (ng g) (r+1) s' t' a' b' :=
          Finset.sum_nonneg (fun _ _ => ENNReal.toReal_nonneg)
        have hRemPos : 0 ≤ remainderCapRectangleMoment H T g (ng g) (r+1) s' t' a' b' :=
          Finset.sum_nonneg (fun _ _ => integral_nonneg (fun _ => ENNReal.toReal_nonneg))
        have hEq := (native_score_mixed_rectangle_tuple_moment_eq A hc T (βs g) W₀ Slices MI
          T₀ 0 B₀ s' t' a' b' Col hg hn (hLabels g _) (L g) hW hW' (hLen g hg hn) (hBox g hg hn)
          hs' (fun i => htUpper (j i)) (fun i => hWindow (j i))).2
        change ENNReal.ofReal (disjointCapRectangleMoment T g (ng g) (r+1) s' t' a' b') + Rem g = _
        rw [hRemEq,← ENNReal.ofReal_add hStarPos hRemPos,←hD.2,←hEq]
        apply lintegral_congr
        intro Y
        rw [←Nat.cast_prod]
        exact congrArg (fun k : ℕ => (k:ℝ≥0∞)) (native_mixed_factorial_eq_filtered_tuple_card A hc T (βs g) T₀ 0 B₀
          (fun i => (s i:ℝ)) (fun i => (t i:ℝ)) a b Y (by omega) hn hdis α (r+1) e).symm

end WP.V5.DenseCapCount
