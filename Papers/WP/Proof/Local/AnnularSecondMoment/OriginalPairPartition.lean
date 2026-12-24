import Papers.WP.Proof.Local.AnnularSecondMoment.OriginalLeading
import Papers.WP.Proof.Geometry.SimpleTruncatedMoments.SquarePartition

/-! The exact same-surface bridge from the native two-waist cut windows to
the full annular moment, including the diagonal and intersecting waists. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000

universe u v w z
open Set MeasureTheory
open scoped Classical BigOperators ENNReal

namespace WP.V5.Local.AnnularVariance
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.AnnularMean WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.SimplePairs
open WP.V5.Stage1.SimpleFirstMean

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  (T : MulticurveTopology.{u,v,w,z} G H) (AC : AmbientCurveCompatibility A T)
  {g n : ℕ} (X : G.Moduli g n (fun _ => 0)) (L : ℝ)

/-- A native window and an old pair with disjoint traces enumerate exactly
the same two original primitive curves, in the same order. The equivalence
makes no identification of legacy orbit membership with native cut data. -/
def twoWindowEquivDisjointPairs :
    Window (A.model g n X) 2 L ≃ {p : Pair H X L // Disjoint H T p} := by
  let e := A.primitiveEquiv g n X
  let unlift (σ : Window (A.model g n X) 2 L) (i : Fin 2) : Curve H X L :=
    ⟨e.symm (σ.val i), Finset.mem_filter.mpr ⟨
      (H.mem_shortPrimitive X L _).mpr (by
        rw [← A.length_eq, show e (e.symm (σ.val i)) = σ.val i from e.apply_symm_apply _]
        exact σ.property.2.2.2 i),
      (AC.simple_iff g n X _).mpr (by
        change SimpleTrace (A.model g n X) (e (e.symm (σ.val i)))
        rw [e.apply_symm_apply]
        exact σ.property.2.1 i)⟩⟩
  let toPair (σ : Window (A.model g n X) 2 L) : Pair H X L := (unlift σ 0, unlift σ 1)
  have unlift_tuple (σ : Window (A.model g n X) 2 L) (i : Fin 2) :
      tuple H (toPair σ) i = e.symm (σ.val i) := by
    fin_cases i <;> rfl
  refine
    { toFun := fun σ => ⟨toPair σ, ?_⟩
      invFun := fun p => ⟨e ∘ tuple H p.val, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · constructor
    · apply (tuple_injective_iff H (toPair σ)).mp
      intro i j hij
      rw [unlift_tuple,unlift_tuple] at hij
      exact σ.property.1 (e.symm.injective hij)
    · apply (tuple_disjoint_iff H T (toPair σ)).mp
      intro i j hij
      have hne : tuple H (toPair σ) i ≠ tuple H (toPair σ) j := by
        rw [unlift_tuple, unlift_tuple]
        exact fun h => hij (σ.property.1 (e.symm.injective h))
      apply (AC.disjoint_iff g n X _ _ hne).mpr
      change _root_.Disjoint ((A.model g n X).curves.trace (e (tuple H (toPair σ) i)))
        ((A.model g n X).curves.trace (e (tuple H (toPair σ) j)))
      rw [unlift_tuple,unlift_tuple,e.apply_symm_apply,e.apply_symm_apply]
      exact σ.property.2.2.1 i j hij
  · refine ⟨e.injective.comp ((tuple_injective_iff H p.val).mpr p.property.1),?_,?_,?_⟩
    · intro i
      apply (AC.simple_iff g n X _).mp
      fin_cases i
      · exact curve_simple H p.val.1
      · exact curve_simple H p.val.2
    · intro i j hij
      have hne : tuple H p.val i ≠ tuple H p.val j :=
        fun h => hij (((tuple_injective_iff H p.val).mpr p.property.1) h)
      exact (AC.disjoint_iff g n X _ _ hne).mp
        ((tuple_disjoint_iff H T p.val).mpr p.property.2 i j hij)
    · intro i
      change (A.model g n X).curves.length (e (tuple H p.val i)) ≤ L
      rw [A.length_eq]
      fin_cases i
      · exact curve_length_le H p.val.1
      · exact curve_length_le H p.val.2
  · intro σ
    apply Subtype.ext
    funext i
    change e (tuple H (toPair σ) i) = σ.val i
    rw [unlift_tuple,e.apply_symm_apply]
  · intro p
    apply Subtype.ext
    apply Prod.ext <;> apply Subtype.ext <;>
      change e.symm (e _) = _ <;> exact e.symm_apply_apply _

include AC in
/-- Equality is pointwise on the same surface, for arbitrary signed or
nonnegative length weights. -/
theorem native_two_window_sum_eq_disjoint {M : Type*} [AddCommMonoid M]
    (q : (Fin 2 → ℝ) → M) :
    (∑ σ : Window (A.model g n X) 2 L, q (fun i => (A.model g n X).curves.length (σ.val i))) =
      selectedSum H X L (Disjoint H T) q := by
  rw [selectedSum_eq_subtype]
  let E := twoWindowEquivDisjointPairs A T AC X L
  refine (Finset.sum_congr rfl (fun σ _ => ?_)).trans (E.sum_comp _)
  congr 1
  funext i
  let e := A.primitiveEquiv g n X
  fin_cases i
  · change (A.model g n X).curves.length (σ.val 0) = H.length (e.symm (σ.val 0))
    rw [← A.length_eq, show e (e.symm (σ.val 0)) = σ.val 0 from e.apply_symm_apply _]
  · change (A.model g n X).curves.length (σ.val 1) = H.length (e.symm (σ.val 1))
    rw [← A.length_eq, show e (e.symm (σ.val 1)) = σ.val 1 from e.apply_symm_apply _]

/-- The original annular moment's diagonal, disjoint leading, disjoint
nonleading and intersecting terms cover the complete ordered curve product
exactly, before taking any WP expectation. -/
theorem original_waist_pair_four_strata {B : SourceBundle A AC.complete_domain}
    (W0 : ClassicalWPSource B) (hs : WP.Stable g n) (q : (Fin 2 → ℝ) → ℝ≥0∞) :
    pairSum H X L q = selectedSum H X L (Diagonal H) q +
      (originalLeadingWaistPairSum A AC.complete_domain W0 hs L q X +
        originalNonleadingWaistPairSum A AC.complete_domain W0 hs L q X) +
      selectedSum H X L (Nondisjoint H T) q := by
  rw [original_waist_pair_sum_partition, native_two_window_sum_eq_disjoint A T AC]
  exact pairSum_eq_three H T X L q

end WP.V5.Local.AnnularVariance
