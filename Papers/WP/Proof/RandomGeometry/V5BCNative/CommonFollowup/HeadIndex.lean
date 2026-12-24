import Papers.WP.Proof.RandomGeometry.V5BCNative.CommonFollowup.KernelMeasurability

/-! Exact reindexing of the actual h+1 context coproduct by orientation,
complete sibling shape and actual h-context. This is the combinatorial part
of the Fubini/Markov-cylinder induction. -/
noncomputable section
namespace WP.V5.Brownian.BC.Common.Followup
open MeasureTheory Set
open scoped ENNReal

def prefixHeadData (h : ℕ) (d : WP.V5.BC.PrefixIndex (h + 1)) :
    Bool × Shape × WP.V5.BC.PrefixIndex h := by
  rcases d with ⟨c, hc⟩
  cases c with
  | hole => change 0 = h + 1 at hc; omega
  | left u s c =>
    exact (true, s, ⟨c, by change c.depth + 1 = h + 1 at hc; omega⟩)
  | right u s c =>
    exact (false, s, ⟨c, by change c.depth + 1 = h + 1 at hc; omega⟩)

def prefixFromHead (h : ℕ) (d : Bool × Shape × WP.V5.BC.PrefixIndex h) :
    WP.V5.BC.PrefixIndex (h + 1) :=
  if d.1 then
    ⟨.left () d.2.1 d.2.2.val, by
      change d.2.2.val.depth + 1 = h + 1
      rw [d.2.2.property]⟩
  else
    ⟨.right () d.2.1 d.2.2.val, by
      change d.2.2.val.depth + 1 = h + 1
      rw [d.2.2.property]⟩

def prefixHeadEquiv (h : ℕ) :
    WP.V5.BC.PrefixIndex (h + 1) ≃ Bool × Shape × WP.V5.BC.PrefixIndex h where
  toFun := prefixHeadData h
  invFun := prefixFromHead h
  left_inv := by
    rintro ⟨c, hc⟩
    cases c with
    | hole => change 0 = h + 1 at hc; omega
    | left u s c => cases u; rfl
    | right u s c => cases u; rfl
  right_inv := by
    rintro ⟨b, s, c⟩
    cases b <;> rfl

/-- No discarded shapes or unspecified prefix weights: this is the actual
countable coproduct, reindexed once by its literal head constructor. -/
theorem infinitePrefix_sum_head (θ : ℝ) (h : ℕ) :
    WP.V5.BC.infinitePrefixMeasure θ (h + 1) =
      Measure.sum (fun d : Bool × Shape × WP.V5.BC.PrefixIndex h =>
        (WP.V5.BC.infinitePrefixComponent θ (prefixFromHead h d).val).map
          (Sigma.mk (prefixFromHead h d))) := by
  exact (Measure.sum_comp_equiv (prefixHeadEquiv h).symm
    (fun c : WP.V5.BC.PrefixIndex (h + 1) =>
      (WP.V5.BC.infinitePrefixComponent θ c.val).map (Sigma.mk c))).symm

/-- The same reindexing after the proved measurable angle/step coordinate map. -/
theorem mappedInfinitePrefix_sum_head (θ : ℝ) (h : ℕ) :
    (WP.V5.BC.infinitePrefixMeasure θ (h + 1)).map (legacyPrefixToData (h + 1)) =
      Measure.sum (fun d : Bool × Shape × WP.V5.BC.PrefixIndex h =>
        (WP.V5.BC.infinitePrefixComponent θ (prefixFromHead h d).val).map
          (fun p => legacyPrefixToData (h + 1) ⟨prefixFromHead h d, p⟩)) := by
  rw [infinitePrefix_sum_head,
    Measure.map_sum (measurable_legacyPrefixToData (h + 1)).aemeasurable]
  apply congrArg Measure.sum
  funext d
  exact Measure.map_map (measurable_legacyPrefixToData (h + 1))
    (WP.V5.BC.measurable_sigma_inclusion (prefixFromHead h d))

end WP.V5.Brownian.BC.Common.Followup
