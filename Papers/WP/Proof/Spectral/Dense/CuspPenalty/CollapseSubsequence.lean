import Papers.WP.Proof.Spectral.Dense.CuspPenalty.SupercubicCollapse

/-! Final subsequence step of Theorem 18.1 on the exact original scaled
spectrum. The subcubic and finite-cubic good-cutoff branches are still
explicit. The supercubic proof and compact-test argument are reused. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Set Filter MeasureTheory
open scoped Classical ENNReal NNReal UpperHalfPlane MatrixGroups Topology CompactlySupported

namespace WP.V5.DenseGeometry
open WP WP.External WP.External.HyperbolicPacking WP.Probability
open WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Task2.CriticalMoving.Joint WP.V5.Task2.CriticalMoving.Next
open WP.V5.Stage1.PruningCapScoreComparison
open WP.V5.DenseShifts
universe u v w

/-- Any subsequence has a further subsequence on which the original
cusp/genus ratio lies in one of the three convergence cases of P.2. -/
theorem dense_collapse_three_subsequence_cases (n : ℕ → ℕ) (p : ℕ → ℝ≥0∞)
    (hZero : ∀ a : ℕ → ℕ, Tendsto a atTop atTop →
      Tendsto (fun k => (n (a k):ℝ)/(a k:ℝ)^3) atTop (𝓝 0) →
      Tendsto (p ∘ a) atTop (𝓝 0))
    (hCubic : ∀ a : ℕ → ℕ, Tendsto a atTop atTop → ∀ c : ℝ, 0 < c →
      Tendsto (fun k => (n (a k):ℝ)/(a k:ℝ)^3) atTop (𝓝 c) →
      Tendsto (p ∘ a) atTop (𝓝 0))
    (hTop : ∀ a : ℕ → ℕ, Tendsto a atTop atTop →
      Tendsto (fun k => (n (a k):ℝ)/(a k:ℝ)^3) atTop atTop →
      Tendsto (p ∘ a) atTop (𝓝 0)) :
    Tendsto p atTop (𝓝 0) := by
  apply tendsto_of_subseq_tendsto
  intro a ha
  let r := fun k => (n (a k):ℝ)/(a k:ℝ)^3
  let R := ENNReal.ofReal ∘ r
  obtain ⟨c,_,b,hb,hl⟩ := (isCompact_univ : IsCompact (univ:Set ℝ≥0∞)).tendsto_subseq
    (x:=R) (fun _ => mem_univ _)
  refine ⟨b,?_⟩
  have hGen : Tendsto (a ∘ b) atTop atTop := ha.comp hb.tendsto_atTop
  change Tendsto (p ∘ (a ∘ b)) atTop (𝓝 0)
  by_cases hInf : c = ⊤
  · subst c
    apply hTop _ hGen
    apply tendsto_atTop.mpr
    intro M
    filter_upwards [hl.eventually_const_lt (ENNReal.ofReal_lt_top : ENNReal.ofReal M < ⊤)] with k hk
    exact le_of_not_gt fun h => (not_lt_of_ge (ENNReal.ofReal_le_ofReal h.le)) hk
  · have hr := (ENNReal.continuousAt_toReal hInf).tendsto.comp hl
    have hLim : Tendsto (fun k => (n ((a ∘ b) k):ℝ)/((a ∘ b) k:ℝ)^3) atTop (𝓝 c.toReal) := by
      apply hr.congr'
      exact Eventually.of_forall fun k => ENNReal.toReal_ofReal (by dsimp [r]; positivity)
    by_cases hc : c.toReal = 0
    · rw [hc] at hLim
      exact hZero _ hGen hLim
    · exact hCubic _ hGen _ (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm (show c.toReal ≠ 0 from hc))) hLim

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc}
  (W : ClassicalWPSource B) (hG : SourceGraphCertificates W)
  (Reg : SpectralClassicalRegularity W hG)

/-- The original scaled actual positive spectral shortfall event. -/
def sourceCollapsePrefixShortfall (n : ℕ → ℕ) (r : ℕ) (t : ℝ≥0) (g : ℕ) : ℝ≥0∞ :=
  wpProbability G g (n g)
    {X | (sourceDenseSpectrumPointAg W hG Reg g (n g) X).count ℝ≥0
      (nnrealPrefixWindow t) < r}

/-- An original supercubic subsequence admits a full supercubic sequence
preserving every sample index in its range. -/
theorem exists_supercubic_cusp_sequence_extension
    (n : ℕ → ℕ) (hn : DenseGrowth n) (a : ℕ → ℕ)
    (hSuper : Tendsto (fun k => (n (a k):ℝ)/(a k:ℝ)^3) atTop atTop) :
    ∃ n' : ℕ → ℕ, (∀ k, n' (a k) = n (a k)) ∧ DenseGrowth n' ∧
      Tendsto (fun g => (n' g:ℝ)/(g:ℝ)^3) atTop atTop := by
  let n' := fun g : ℕ => if g ∈ range a then n g else g^4
  have hG' : Tendsto (fun g : ℕ => (g:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hn' : DenseGrowth n' := by
    apply tendsto_atTop.mpr
    intro M
    filter_upwards [hn.eventually_ge_atTop M,hG'.eventually_ge_atTop (max 1 M),
      eventually_ge_atTop (1:ℕ)] with g hg hBig hg₀
    by_cases h : g ∈ range a
    · simpa only [n',ite_eq_left h] using hg
    · have hp : 0 < (g:ℝ) := by exact_mod_cast (show 0<g by omega)
      have he : (n' g:ℝ)/(g:ℝ) = (g:ℝ)^3 := by
        simp only [n',ite_eq_right h,Nat.cast_pow]
        field_simp [hp.ne']
      rw [he]
      exact ((le_max_right _ _).trans hBig).trans (le_self_pow₀ ((le_max_left _ _).trans hBig) (by omega))
  have hS' : Tendsto (fun g => (n' g:ℝ)/(g:ℝ)^3) atTop atTop := by
    apply tendsto_atTop.mpr
    intro M
    obtain ⟨k₀,hk₀⟩ := eventually_atTop.mp (hSuper.eventually_ge_atTop M)
    filter_upwards [eventually_ge_atTop ((Finset.range k₀).sup a + 1),
      hG'.eventually_ge_atTop M,eventually_ge_atTop (1:ℕ)] with g hGen hR hg₀
    by_cases h : g ∈ range a
    · obtain ⟨k,rfl⟩ := h
      have hk : k₀ ≤ k := by
        by_contra! hk
        have h := Finset.le_sup (f:=a) (Finset.mem_range.mpr hk)
        omega
      simpa only [n',ite_eq_left (mem_range_self _)] using hk₀ k hk
    · have hp : 0 < (g:ℝ) := by exact_mod_cast (show 0<g by omega)
      have he : (n' g:ℝ)/(g:ℝ)^3 = (g:ℝ) := by
        simp only [n',ite_eq_right h,Nat.cast_pow]
        field_simp [hp.ne']
      rwa [he]
  exact ⟨n', fun k => ite_eq_left (mem_range_self k), hn', hS'⟩

private theorem supercubic_subsequence_collapse_shortfall
    (hClassical : FinitePunctureNegativeFormBound W hG)
    (n : ℕ → ℕ) (hn : DenseGrowth n) (r : ℕ) (t : ℝ≥0) (ht : 0 < t)
    (a : ℕ → ℕ) (ha : Tendsto a atTop atTop)
    (hSuper : Tendsto (fun k => (n (a k):ℝ)/(a k:ℝ)^3) atTop atTop) :
    Tendsto (sourceCollapsePrefixShortfall W hG Reg n r t ∘ a) atTop (𝓝 0) := by
  obtain ⟨n',hSame,hn',hS'⟩ := exists_supercubic_cusp_sequence_extension n hn a hSuper
  have hev := source_supercubic_scaled_levels_collapse W hG Reg hClassical n' hn' hS' r t ht
  have hEq : ∀ᶠ k in atTop, (sourceCollapsePrefixShortfall W hG Reg n r t ∘ a) k = 0 := by
    filter_upwards [ha.eventually hev] with k hk
    rw [hSame k] at hk
    change sourceCollapsePrefixShortfall W hG Reg n r t (a k) = 0
    unfold sourceCollapsePrefixShortfall
    rw [show {X : G.Moduli (a k) (n (a k)) (fun _=>0) |
        (sourceDenseSpectrumPointAg W hG Reg (a k) (n (a k)) X).count ℝ≥0
          (nnrealPrefixWindow t) < r} = ∅ from
      Set.eq_empty_iff_forall_notMem.mpr (fun X hX => (not_lt_of_ge (hk X)) hX),measure_empty]
  exact tendsto_const_nhds.congr' (hEq.mono fun _ he => he.symm)

/-- Final argument of Theorem 18.1 using the exact original spectrum.
Its two remaining good-cutoff branches are explicit internal results.
The supercubic proof is supplied by the registered finite-puncture bound. -/
theorem source_dense_scaled_levels_collapse_of_two_branches
    (hClassical : FinitePunctureNegativeFormBound W hG)
    (n : ℕ → ℕ) (hn : DenseGrowth n) (_hWindow : CollapseWindow n)
    (r : ℕ) (t : ℝ≥0) (ht : 0 < t)
    (hSub : ∀ a : ℕ → ℕ, Tendsto a atTop atTop →
      Tendsto (fun k => (n (a k):ℝ)/(a k:ℝ)^3) atTop (𝓝 0) →
      Tendsto (sourceCollapsePrefixShortfall W hG Reg n r t ∘ a) atTop (𝓝 0))
    (hCubic : ∀ a : ℕ → ℕ, Tendsto a atTop atTop → ∀ c : ℝ, 0 < c →
      Tendsto (fun k => (n (a k):ℝ)/(a k:ℝ)^3) atTop (𝓝 c) →
      Tendsto (sourceCollapsePrefixShortfall W hG Reg n r t ∘ a) atTop (𝓝 0)) :
    Tendsto (sourceCollapsePrefixShortfall W hG Reg n r t) atTop (𝓝 0) :=
  dense_collapse_three_subsequence_cases n _ hSub hCubic
    (supercubic_subsequence_collapse_shortfall W hG Reg hClassical n hn r t ht)

/-- Divergence of the actual unit-prefix counts forces vanishing mass
on every vague compact, exactly as in Theorem 18.1. -/
theorem source_dense_collapse_no_compact_spectral_mass
    (n : ℕ → ℕ) (hCollapse : ∀ r, Tendsto (sourceCollapsePrefixShortfall W hG Reg n r 1)
      atTop (𝓝 0)) (K : Set (PointMeasure ℝ≥0)) (hK : IsCompact K) :
    Tendsto (fun g => wpProbability G g (n g)
      {X | sourceDenseSpectrumPointAg W hG Reg g (n g) X ∈ K}) atTop (𝓝 0) := by
  obtain ⟨r,hr⟩ := exists_unit_prefix_count_bound_on_compact K hK
  let f : ℕ → ℝ≥0∞ := fun g => wpProbability G g (n g)
    {X | sourceDenseSpectrumPointAg W hG Reg g (n g) X ∈ K}
  have hb : ∀ᶠ g in atTop, f g ≤ sourceCollapsePrefixShortfall W hG Reg n r 1 g :=
    Eventually.of_forall fun g => measure_mono (fun X hX => hr _ hX)
  apply tendsto_order.mpr
  refine ⟨fun x hx => (not_lt_of_ge (bot_le : 0 ≤ x) hx).elim,?_⟩
  intro x hx
  filter_upwards [hb,(hCollapse r).eventually_lt_const hx] with g h₁ h₂
  exact h₁.trans_lt h₂

end WP.V5.DenseGeometry
