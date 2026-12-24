import Papers.WP.Proof.RandomGeometry.V5BCNative.CommonFollowup.LeftComponentFubini
import Papers.WP.Proof.RandomGeometry.V5BCNative.CommonFollowup.HeadIndex

/-! The two actual component disintegrations applied to the same retained
prefix code, then reindexed over all actual head decompositions. -/
noncomputable section
namespace WP.V5.Brownian.BC.Common.Followup
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

def headPrefixCode (h : ℕ) (b : Bool) (s : Shape) (c : WP.V5.BC.PrefixIndex h)
    (q : (ℝ × ℝ) × WP.V5.BC.Coordinates s × WP.V5.BC.Coordinates (c.val.plug .nil)) :
    PrefixData (h + 1) :=
  Fin.cons (b, (q.1, (⟨s, q.2.1⟩ : FiniteTree)))
    (legacyPrefixToData h ⟨c, q.2.2⟩)

theorem measurable_headPrefixCode (h : ℕ) (b : Bool) (s : Shape)
    (c : WP.V5.BC.PrefixIndex h) : Measurable (headPrefixCode h b s c) := by
  have ht : Measurable (fun x : WP.V5.BC.Coordinates (c.val.plug .nil) =>
      (⟨c, x⟩ : WP.V5.BC.PrefixSpace h)) := WP.V5.BC.measurable_sigma_inclusion c
  apply measurable_pi_iff.mpr
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact measurable_const.prodMk
      (measurable_fst.prodMk ((WP.V5.BC.measurable_sigma_inclusion s).comp measurable_snd.fst))
  · exact (measurable_pi_iff.mp (measurable_legacyPrefixToData h) j).comp
      (ht.comp measurable_snd.snd)

theorem right_head_code (h : ℕ) (s : Shape) (c : WP.V5.BC.PrefixIndex h)
    (p : WP.V5.BC.Coordinates (.node () s (c.val.plug .nil))) :
    legacyPrefixToData (h + 1) ⟨prefixFromHead h (false, s, c), p⟩ =
      headPrefixCode h false s c (WP.V5.BC.splitBranch s (c.val.plug .nil) p) := by
  rcases c with ⟨c, hc⟩
  subst h
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

theorem left_head_code (h : ℕ) (s : Shape) (c : WP.V5.BC.PrefixIndex h)
    (p : WP.V5.BC.Coordinates (.node () (c.val.plug .nil) s)) :
    legacyPrefixToData (h + 1) ⟨prefixFromHead h (true, s, c), p⟩ =
      headPrefixCode h true s c (leftSpineSplit s c.val p) := by
  rcases c with ⟨c, hc⟩
  subst h
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

theorem right_head_component (θ : SpineType) (h : ℕ) (s : Shape)
    (c : WP.V5.BC.PrefixIndex h) :
    (WP.V5.BC.infinitePrefixComponent θ.val (prefixFromHead h (false, s, c)).val).map
      (fun p => legacyPrefixToData (h + 1) ⟨prefixFromHead h (false, s, c), p⟩) =
      (branchIntegratedMeasure θ.val s c.val).map (headPrefixCode h false s c) := by
  have hc : (fun p : WP.V5.BC.Coordinates (.node () s (c.val.plug .nil)) =>
      legacyPrefixToData (h + 1) ⟨prefixFromHead h (false, s, c), p⟩) =
      headPrefixCode h false s c ∘ WP.V5.BC.splitBranch s (c.val.plug .nil) :=
    funext (right_head_code h s c)
  change (WP.V5.BC.infinitePrefixComponent θ.val (.right () s c.val)).map
    (fun p : WP.V5.BC.Coordinates (.node () s (c.val.plug .nil)) =>
      legacyPrefixToData (h + 1) ⟨prefixFromHead h (false, s, c), p⟩) = _
  rw [hc]
  erw [← Measure.map_map (measurable_headPrefixCode h false s c)
    (WP.V5.BC.splitBranch s (c.val.plug .nil)).measurable, right_component_disintegration]

theorem left_head_component (θ : SpineType) (h : ℕ) (s : Shape)
    (c : WP.V5.BC.PrefixIndex h) :
    (WP.V5.BC.infinitePrefixComponent θ.val (prefixFromHead h (true, s, c)).val).map
      (fun p => legacyPrefixToData (h + 1) ⟨prefixFromHead h (true, s, c), p⟩) =
      (branchIntegratedMeasure θ.val s c.val).map (headPrefixCode h true s c) := by
  have hc : (fun p : WP.V5.BC.Coordinates (.node () (c.val.plug .nil) s) =>
      legacyPrefixToData (h + 1) ⟨prefixFromHead h (true, s, c), p⟩) =
      headPrefixCode h true s c ∘ leftSpineSplit s c.val := funext (left_head_code h s c)
  change (WP.V5.BC.infinitePrefixComponent θ.val (.left () s c.val)).map
    (fun p : WP.V5.BC.Coordinates (.node () (c.val.plug .nil) s) =>
      legacyPrefixToData (h + 1) ⟨prefixFromHead h (true, s, c), p⟩) = _
  rw [hc]
  erw [← Measure.map_map (measurable_headPrefixCode h true s c)
    (leftSpineSplit s c.val).measurable, left_component_disintegration]

/-- Full actual h+1 measure as a sum of generated head/sibling/tail components.
HeadNormalForm and MarkovNormalForm aggregate this into the Markov bind without geometry. -/
theorem mappedInfinitePrefix_components (θ : SpineType) (h : ℕ) :
    (WP.V5.BC.infinitePrefixMeasure θ.val (h + 1)).map (legacyPrefixToData (h + 1)) =
      Measure.sum (fun d : Bool × Shape × WP.V5.BC.PrefixIndex h =>
        (branchIntegratedMeasure θ.val d.2.1 d.2.2.val).map
          (headPrefixCode h d.1 d.2.1 d.2.2)) := by
  rw [mappedInfinitePrefix_sum_head]
  apply congrArg Measure.sum
  funext d
  rcases d with ⟨b, s, c⟩
  cases b
  · exact right_head_component θ h s c
  · exact left_head_component θ h s c

end WP.V5.Brownian.BC.Common.Followup
