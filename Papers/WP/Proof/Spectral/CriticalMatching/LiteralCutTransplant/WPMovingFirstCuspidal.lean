import Papers.WP.Proof.Spectral.CriticalMatching.CriticalSplit.CompactStats
import Papers.WP.Proof.Probability.PointMeasureAtoms
import Papers.WP.Proof.Spectral.V5NumericalDefinitions

/-! The smallest actual cuspidal eigenvalue and its moving-edge defect in
Corollary 16.2, including the empty-spectrum convention. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w

namespace WP.V5.Stage1.LiteralCutTransplant

open Set Filter MeasureTheory WP.Probability WP.RandomGeometry
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Stage1.CriticalSplit
open WP.V5.Stage1.ActualCuspidalExclusion WP.V5.Stage1.SharpCountMatching
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open scoped ENNReal _root_.Topology

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc₀ : CompleteAmbient A} {B : SourceBundle A hc₀} {W : ClassicalWPSource B}
  (hG : SourceGraphCertificates W) (Q : SpectralClassicalRegularity W hG)

/-- The bottom positive cuspidal eigenvalue below one quarter, with one
quarter as the default when the same actual cuspidal spectrum is empty. -/
def movingSourceCuspidalGap (g n : ℕ) (X : G.Moduli g n (fun _=>0)) : ℝ :=
  sInf (insert (1/4) (Subtype.val '' (actualCuspidalPoint W hG Q g n X).toMeasure.support))

private theorem movingSourceCuspidalGap_lower_set (g n : ℕ) (X : G.Moduli g n (fun _=>0))
    (t : ℝ) (ht : t≤1/4)
    (h : ∀ x∈(actualCuspidalPoint W hG Q g n X).toMeasure.support,t≤x.val) :
    t ≤ movingSourceCuspidalGap hG Q g n X := by
  unfold movingSourceCuspidalGap
  apply le_csInf ⟨1/4,mem_insert _ _⟩
  rintro y (rfl|⟨x,hx,rfl⟩)
  · exact ht
  · exact h x hx

private theorem movingSourceCuspidalGap_le_quarter (g n : ℕ) (X : G.Moduli g n (fun _=>0)) :
    movingSourceCuspidalGap hG Q g n X≤1/4 := by
  apply csInf_le _ (mem_insert _ _)
  refine ⟨0,?_⟩
  rintro y (rfl|⟨x,_,rfl⟩)
  · norm_num
  · exact x.property.1

/-- The infimum is the smallest actual cuspidal eigenvalue whenever there is
an atom, including its true spectral multiplicity. -/
theorem movingSourceCuspidalGap_attained (g n : ℕ) (X : G.Moduli g n (fun _=>0))
    (h : (actualCuspidalPoint W hG Q g n X).toMeasure.support.Nonempty) :
    ∃ e : ActualOperator.LowEnergy,(actualCuspidalPoint W hG Q g n X).toMeasure {e}≠0 ∧
      movingSourceCuspidalGap hG Q g n X=e.val := by
  let : LocallyCompactSpace ActualOperator.LowEnergy := isLocallyClosed_Ico.locallyCompactSpace
  let ξ := actualCuspidalPoint W hG Q g n X
  obtain ⟨x,hx⟩ := h
  let Bₓ := ModelGap.lowPrefixWindow x.val x.property.2
  have hFinite : (Bₓ.carrier∩ξ.toMeasure.support).Finite :=
    pointMeasure_finite_atoms_of_measure_lt_top ξ (window_measure_lt_top _ ξ.toMeasure Bₓ)
  have hNonempty : (Bₓ.carrier∩ξ.toMeasure.support).Nonempty := ⟨x,by change x.val ≤ x.val; exact le_rfl,hx⟩
  obtain ⟨e,he,hmin⟩ := Set.exists_min_image (Bₓ.carrier∩ξ.toMeasure.support) Subtype.val hFinite hNonempty
  refine ⟨e,(pointMeasure_mem_support_iff ξ e).mp he.2,le_antisymm ?_ ?_⟩
  · apply csInf_le _ (mem_insert_of_mem _ (mem_image_of_mem Subtype.val he.2))
    refine ⟨0,?_⟩
    rintro y (rfl|⟨z,_,rfl⟩)
    · norm_num
    · exact z.property.1
  · apply movingSourceCuspidalGap_lower_set hG Q g n X e.val e.property.2.le
    intro z hz
    by_cases ht : z.val≤x.val
    · exact hmin z ⟨ht,hz⟩
    · exact he.1.trans (not_le.mp ht).le

/-- If there is no original cuspidal eigenvalue below one quarter, the
spectral bottom used in the corollary has exactly its prescribed default. -/
theorem movingSourceCuspidalGap_of_empty (g n : ℕ) (X : G.Moduli g n (fun _=>0))
    (h : (actualCuspidalPoint W hG Q g n X).toMeasure.support=∅) :
    movingSourceCuspidalGap hG Q g n X=1/4 := by simp [movingSourceCuspidalGap,h]

/-- The literal normalized first cuspidal deficit tends to zero in WP
probability using the original K.4 exhaustion. -/
theorem wp_moving_first_cuspidal_deficit_tendsto_zero
    (n : ℕ→ℕ) (hp : ∀ᶠ g in atTop,0<cuspScale g (n g))
    (hCusp : ∀ a>0,Tendsto (fun g=>wpProbability G g (n g)
      {X|sourceCuspWindow W hG g (n g) (1/4-a*(cuspScale g (n g))^2) X≠0}) atTop (𝓝 0))
    (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun g=>wpProbability G g (n g)
      {X | ε≤|(1/4-movingSourceCuspidalGap hG Q g (n g) X)/(cuspScale g (n g))^2|}) atTop (𝓝 0) := by
  let : LocallyCompactSpace ActualOperator.LowEnergy := isLocallyClosed_Ico.locallyCompactSpace
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hCusp (ε/2) (by positivity))
    (Eventually.of_forall fun _=>zero_le)
  filter_upwards [hp] with g hg
  let t := 1/4-ε/2*(cuspScale g (n g))^2
  have ht : t<1/4 := sub_lt_self _ (mul_pos (by positivity) (sq_pos_of_pos hg))
  apply measure_mono
  intro X hX
  by_contra hn
  have hW := actualCuspidalPoint_prefix W hG Q g (n g) t ht X
  have h0 : sourceCuspWindow W hG g (n g) t X=0 := not_not.mp hn
  rw [←PointMeasure.count_spec,h0] at hW
  have hLower := movingSourceCuspidalGap_lower_set hG Q g (n g) X t ht.le
    (fun x hx=>by
      apply le_of_not_ge
      intro hx'
      have hAtom := (pointMeasure_mem_support_iff (actualCuspidalPoint W hG Q g (n g) X) x).mp hx
      exact hAtom (nonpos_iff_eq_zero.mp ((measure_mono
        (singleton_subset_iff.mpr (show x∈(ModelGap.lowPrefixWindow t ht).carrier from hx'))).trans hW.le)))
  have hUpper := movingSourceCuspidalGap_le_quarter hG Q g (n g) X
  change ε≤|(1/4-movingSourceCuspidalGap hG Q g (n g) X)/(cuspScale g (n g))^2| at hX
  rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr hUpper) (sq_nonneg _)),le_div_iff₀ (sq_pos_of_pos hg)] at hX
  have hm := mul_pos hε (sq_pos_of_pos hg)
  dsimp only [t] at hLower
  linarith

end WP.V5.Stage1.LiteralCutTransplant
