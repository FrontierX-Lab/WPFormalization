import Papers.WP.Proof.Local.FixedTuple.FiniteReindex

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped ENNReal Classical
namespace WP.V5.Local.FixedTuple
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.Factorial WP.V5.Local.Factorial.InversionProof

/-- The countable Borel sum is EXACTLY the original finite sum of ordered
primitive-window tuples, filtered by their actual unread deck tuple. -/
theorem tupleSum_eq_finite (Gamma : SurfaceGroup) (R : ℝ) (j : ℕ)
    (S : Set (PrimitiveDeckTuple Gamma j)) (f : (Fin j → PSL2) → ℝ≥0∞) (h : PSL2) :
    tupleSum Gamma R j S f h=
      ∑ t : OrderedTuple (framedConfiguration Gamma R h).atoms j,
        if unreadTuple Gamma R j h t ∈ S then f (fun i => (t.val i).val) else 0 := by
  calc
    _ = ∑' a : {a : PrimitiveDeckTuple Gamma j // h ∈ windowFrames Gamma R j a},
        if a.val ∈ S then f (readTuple Gamma j h a.val) else 0 := by
      unfold tupleSum
      refine Eq.trans ?_ (tsum_subtype {a : PrimitiveDeckTuple Gamma j | h ∈ windowFrames Gamma R j a}
        (fun a => if a ∈ S then f (readTuple Gamma j h a) else 0)).symm
      apply tsum_congr
      intro a
      by_cases hw : h ∈ windowFrames Gamma R j a <;> by_cases hs : a ∈ S <;>
        simp [Set.indicator,hw,hs]
    _ = ∑' t : OrderedTuple (framedConfiguration Gamma R h).atoms j,
        if unreadTuple Gamma R j h t ∈ S then f (fun i => (t.val i).val) else 0 := by
      rw [←(windowTupleEquiv Gamma R j h).tsum_eq]
      apply tsum_congr
      intro t
      change (if unreadTuple Gamma R j h t ∈ S then
        f (readTuple Gamma j h (unreadTuple Gamma R j h t)) else 0)=_
      have hr : readTuple Gamma j h (unreadTuple Gamma R j h t)=(fun i => (t.val i).val) :=
        funext (read_unreadTuple Gamma R j h t)
      rw [hr]
    _ = _ := tsum_fintype _

end WP.V5.Local.FixedTuple
