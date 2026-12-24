import Papers.WP.Proof.Local.PositiveTupleSplit.Partition
import Papers.WP.Proof.Local.CarrierIntegrability.Signed

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane Classical ENNReal
namespace WP.V5.Stage1.PositiveTupleSplit
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.FixedTuple WP.V5.Local.CarrierPartition WP.V5.Local.CarrierIntegrability
open WP.V5.Local.TupleIntegral
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
  (SP : SupportingPieceClassics B hc)

/-- Exact SIGNED positive-order identity for the finite actual window sum.
No integrability hypothesis is needed for this pointwise statement. -/
theorem signed_quotient_three_support_partition (R : ℝ) (j : ℕ) (hj : 0<j)
    (f : (Fin j → PSL2) → ℝ) (fr : FrameBundle (sourceGroup B.surface h)) :
    signedQuotientTupleSum (sourceGroup B.surface h) R j univ (univTupleSubset_invariant _ j) f fr =
      signedQuotientTupleSum (sourceGroup B.surface h) R j (parabolicTupleSubset B h j)
        (parabolicTupleSubset_invariant B h j) f fr+
      signedQuotientTupleSum (sourceGroup B.surface h) R j (simpleCyclicTupleSubset B hc h j)
        (simpleCyclicTupleSubset_invariant B hc h j) f fr+
      signedQuotientTupleSum (sourceGroup B.surface h) R j (nonannularPrimitiveTupleSubset B hc h SP j)
        (nonannularPrimitiveTupleSubset_invariant B hc h SP j) f fr := by
  induction fr using Quotient.inductionOn with
  | h x =>
    change signedQuotientTupleSum (sourceGroup B.surface h) R j univ (univTupleSubset_invariant _ j) f
        (frameProjection (sourceGroup B.surface h) x) =
      signedQuotientTupleSum (sourceGroup B.surface h) R j (parabolicTupleSubset B h j)
        (parabolicTupleSubset_invariant B h j) f (frameProjection (sourceGroup B.surface h) x)+
      signedQuotientTupleSum (sourceGroup B.surface h) R j (simpleCyclicTupleSubset B hc h j)
        (simpleCyclicTupleSubset_invariant B hc h j) f (frameProjection (sourceGroup B.surface h) x)+
      signedQuotientTupleSum (sourceGroup B.surface h) R j (nonannularPrimitiveTupleSubset B hc h SP j)
        (nonannularPrimitiveTupleSubset_invariant B hc h SP j) f (frameProjection (sourceGroup B.surface h) x)
    simp_rw [signedQuotientTupleSum_projection]
    simp only [Set.mem_univ,ite_true,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _ht
    let a := unreadTuple (sourceGroup B.surface h) R j x t
    obtain ⟨hps,hpn,hsn⟩ := support_subsets_disjoint B hc h SP j
    rcases primitive_tuple_three_supports B hc h hj a SP with hp | hs | hn
    · have hp' : a∈parabolicTupleSubset B h j := hp
      have hs' : a∉simpleCyclicTupleSubset B hc h j := fun hs => Set.disjoint_left.mp hps hp' hs
      have hn' : a∉nonannularPrimitiveTupleSubset B hc h SP j := fun hn => Set.disjoint_left.mp hpn hp' hn
      simp only [show unreadTuple (sourceGroup B.surface h) R j x t=a from rfl,hp',hs',hn',ite_true,ite_false,add_zero]
    · have hs' : a∈simpleCyclicTupleSubset B hc h j := hs
      have hp' : a∉parabolicTupleSubset B h j := fun hp => Set.disjoint_left.mp hps hp hs'
      have hn' : a∉nonannularPrimitiveTupleSubset B hc h SP j := fun hn => Set.disjoint_left.mp hsn hs' hn
      simp only [show unreadTuple (sourceGroup B.surface h) R j x t=a from rfl,hp',hs',hn',ite_true,ite_false,zero_add,add_zero]
    · have hp' : a∉parabolicTupleSubset B h j := fun hp => Set.disjoint_left.mp hpn hp hn
      have hs' : a∉simpleCyclicTupleSubset B hc h j := fun hs => Set.disjoint_left.mp hsn hs hn
      simp only [show unreadTuple (sourceGroup B.surface h) R j x t=a from rfl,hp',hs',hn,ite_true,ite_false,zero_add]

include hc in
/-- Every actual filtered bounded-Borel tuple statistic is integrable on the
SAME finite-area source. This derives the absolute bound from the proved
uniform count and actual frame-area identity, without assuming it. -/
theorem source_signed_subset_integrable (l : SL2Lift (sourceDeck B.surface))
    (R : ℝ) (hR : 0≤R) (j : ℕ) (S : Set (PrimitiveDeckTuple (sourceGroup B.surface h) j))
    (hS : ConjugationInvariant (sourceGroup B.surface h) j S)
    (f : (Fin j → PSL2) → ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ a, |f a|≤C) :
    Integrable (signedQuotientTupleSum (sourceGroup B.surface h) R j S hS f)
      (frameMeasure (sourceGroup B.surface h)) := by
  obtain ⟨M,hM⟩ := uniform_tupleSum_bound R hR
  have hpt (fr : FrameBundle (sourceGroup B.surface h)) :
      quotientTupleSum (sourceGroup B.surface h) R j S hS (fun a => ENNReal.ofReal |f a|) fr ≤
        (M : ℝ≥0∞)^j*ENNReal.ofReal C := by
    induction fr using Quotient.inductionOn with
    | h x => exact hM _ j S _ _ (fun a => ENNReal.ofReal_le_ofReal (hC a)) x
  have hAbs : (∫⁻ fr, quotientTupleSum (sourceGroup B.surface h) R j S hS
      (fun a => ENNReal.ofReal |f a|) fr ∂frameMeasure (sourceGroup B.surface h))≠⊤ := by
    apply ne_of_lt
    apply lt_of_le_of_lt (lintegral_mono hpt)
    rw [lintegral_const,source_frame_mass_eq B.surface hc h l]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top)
      (lt_top_iff_ne_top.mpr B.surface.finite_area)
  exact (signed_integral_parts (sourceGroup B.surface h) R j S hS f hf _ hAbs).1

/-- The literal SIGNED frame integral partition for positive factorial
order. Normal primitive/support geometry remains explicit; no desired
identity or integrability bound is supplied as an input. -/
theorem signed_frame_three_support_partition (l : SL2Lift (sourceDeck B.surface))
    (R : ℝ) (hR : 0≤R) (j : ℕ) (hj : 0<j)
    (f : (Fin j → PSL2) → ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ a, |f a|≤C) :
    (∫ fr, signedQuotientTupleSum (sourceGroup B.surface h) R j univ
      (univTupleSubset_invariant _ j) f fr ∂frameMeasure (sourceGroup B.surface h)) =
    (∫ fr, signedQuotientTupleSum (sourceGroup B.surface h) R j (parabolicTupleSubset B h j)
      (parabolicTupleSubset_invariant B h j) f fr ∂frameMeasure (sourceGroup B.surface h))+
    (∫ fr, signedQuotientTupleSum (sourceGroup B.surface h) R j (simpleCyclicTupleSubset B hc h j)
      (simpleCyclicTupleSubset_invariant B hc h j) f fr ∂frameMeasure (sourceGroup B.surface h))+
    (∫ fr, signedQuotientTupleSum (sourceGroup B.surface h) R j (nonannularPrimitiveTupleSubset B hc h SP j)
      (nonannularPrimitiveTupleSubset_invariant B hc h SP j) f fr ∂frameMeasure (sourceGroup B.surface h)) := by
  have hp := source_signed_subset_integrable B hc h l R hR j (parabolicTupleSubset B h j)
    (parabolicTupleSubset_invariant B h j) f hf C hC
  have hs := source_signed_subset_integrable B hc h l R hR j (simpleCyclicTupleSubset B hc h j)
    (simpleCyclicTupleSubset_invariant B hc h j) f hf C hC
  have hn := source_signed_subset_integrable B hc h l R hR j (nonannularPrimitiveTupleSubset B hc h SP j)
    (nonannularPrimitiveTupleSubset_invariant B hc h SP j) f hf C hC
  simp_rw [signed_quotient_three_support_partition B hc h SP R j hj f]
  exact (integral_add (hp.add hs) hn).trans (congrArg (fun z => z+_) (integral_add hp hs))

end WP.V5.Stage1.PositiveTupleSplit
