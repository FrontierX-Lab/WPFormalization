import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingDeficitPoint
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingPrefixLaw

/-! The actual positive spectral deficit windows, with the literal
Campbell intensity rates and exact count realization by coupled prefixes. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w

namespace WP.V5.Stage1.LiteralCutTransplant

open Set _root_.Topology MeasureTheory WP.External WP.External.HyperbolicPacking WP.Probability
open WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.ActualPointProcessMatching WP.V5.Stage1.LocalizedLowerCount WP.V5.Stage1.SharpCountMatching
open WP.V5.Spectral.HeckeScalarProof
open scoped ENNReal NNReal _root_.Topology

/-- The original actual spectral deficit bin `[a,b)` on the positive
carrier, including the compactness needed for vague count convergence. -/
def movingDeficitWindow (a b : ℝ) (ha : 0 < a) : RelCompactBorelWindow EdgeDeficit where
  carrier := {x | a ≤ x.val ∧ x.val < b}
  measurableSet := (measurableSet_le measurable_const measurable_subtype_coe).inter
    (measurableSet_lt measurable_subtype_coe measurable_const)
  compactClosure := by
    let : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
    let f (y : ↥(Icc a b)) : EdgeDeficit := ⟨y.val,ha.trans_le y.property.1⟩
    have hf : Continuous f := continuous_subtype_val.subtype_mk _
    have hk := isCompact_range hf
    apply hk.closure_of_subset
    intro x hx
    exact ⟨⟨x.val,hx.1,hx.2.le⟩,Subtype.ext rfl⟩

/-- Exact limiting intensity of the bin used in the actual source count. -/
theorem movingDeficitWindow_intensity (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    movingEdgeIntensity (movingDeficitWindow a b ha).carrier =
      ENNReal.ofReal (edgeIntensityConstant/a-edgeIntensityConstant/b) := by
  have h := movingEdgeIntensity_half_open_interval a b ha hab
  change (movingEdgeIntensity (movingDeficitWindow a b ha).carrier).toReal = _ at h
  rw [← h,ENNReal.ofReal_toReal (window_measure_lt_top EdgeDeficit movingEdgeIntensity (movingDeficitWindow a b ha)).ne]

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc₀ : CompleteAmbient A} {B : SourceBundle A hc₀} {W : ClassicalWPSource B}

/-- The count of an actual moving deficit window is the difference of the
same closed spectral tails, with all multiplicities carried through. -/
theorem movingSourceDeficitPoint_interval_count (hG : SourceGraphCertificates W) (Q : SpectralClassicalRegularity W hG)
    (g n : ℕ) (hs : WP.Stable g n) (hc : 0 < cuspScale g n)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (X : G.Moduli g n (fun _=>0)) :
    (movingSourceDeficitPoint hG Q g n X).count EdgeDeficit (movingDeficitWindow a b ha) =
      movingSourcePrefixCount hG Q g n a X-movingSourcePrefixCount hG Q g n b X := by
  have hb := ha.trans_le hab
  let P := movingSourceDeficitPoint hG Q g n X
  let E (r : ℝ) : Set EdgeDeficit := {x | r ≤ x.val}
  have ht (r : ℝ) (hr : 0 < r) : 1/4-r*(cuspScale g n)^2 < (1/4:ℝ) :=
    sub_lt_self _ (mul_pos hr (sq_pos_of_pos hc))
  have hn (r : ℝ) (hr : 0 < r) : P.toMeasure (E r) = (movingSourcePrefixCount hG Q g n r X:ENNReal) := by
    change (movingSourceDeficitPoint hG Q g n X).toMeasure {x : EdgeDeficit | r ≤ x.val} = _
    rw [movingSourceDeficitPoint_upper_tail hG Q g n hs hc r X,movingSourcePrefixCount,dite_eq_left (ht r hr)]
    exact (sourcePositiveCountNat_cast W hG Q g n _ (ht r hr) X).symm
  have he : (movingDeficitWindow a b ha).carrier = E a \ E b := by
    ext x
    simp only [movingDeficitWindow,E,Set.mem_sdiff,mem_ofPred_eq,not_le]
  have hB : MeasurableSet (E b) := measurableSet_le measurable_const measurable_subtype_coe
  have hFin : P.toMeasure (E b) ≠ ⊤ := by
    rw [hn b hb]
    exact ENNReal.natCast_ne_top _
  have hs' : E b ⊆ E a := fun _ hx => hab.trans hx
  have hCount := P.count_spec EdgeDeficit (movingDeficitWindow a b ha)
  rw [he,measure_sdiff hs' hB.nullMeasurableSet hFin,hn a ha,hn b hb,← ENNReal.natCast_sub] at hCount
  exact_mod_cast hCount.symm

end WP.V5.Stage1.LiteralCutTransplant
