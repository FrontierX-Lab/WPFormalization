import Papers.WP.Proof.Local.PositiveTupleSplit.Sets

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped Classical ENNReal
namespace WP.V5.Stage1.PositiveTupleSplit
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.TupleAnnular
open WP.V5.Local.FixedTuple WP.V5.Local.CarrierPartition
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry

lemma univTupleSubset_invariant (Gamma : SurfaceGroup) (j : ℕ) :
    ConjugationInvariant Gamma j univ := by intro g a;simp

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
  (SP : SupportingPieceClassics B hc)

/-- Exact positive-order partition of the ACTUAL deck primitive tuple sum.
The three summands are genuine parabolic/simple cyclic/nonannular events;
coverage and disjointness were proved geometrically, not supplied as inputs. -/
theorem tuple_three_support_partition (R : ℝ) (j : ℕ) (hj : 0<j)
    (f : (Fin j → PSL2) → ℝ≥0∞) (x : PSL2) :
    tupleSum (sourceGroup B.surface h) R j univ f x =
      tupleSum (sourceGroup B.surface h) R j (parabolicTupleSubset B h j) f x+
      tupleSum (sourceGroup B.surface h) R j (simpleCyclicTupleSubset B hc h j) f x+
      tupleSum (sourceGroup B.surface h) R j (nonannularPrimitiveTupleSubset B hc h SP j) f x := by
  unfold tupleSum
  simp only [Set.mem_univ,ite_true,←ENNReal.tsum_add]
  apply tsum_congr
  intro a
  obtain ⟨hps,hpn,hsn⟩ := support_subsets_disjoint B hc h SP j
  rcases primitive_tuple_three_supports B hc h hj a SP with hp | hs | hn
  · have hp' : a∈parabolicTupleSubset B h j := hp
    have hs' : a∉simpleCyclicTupleSubset B hc h j := fun hs => Set.disjoint_left.mp hps hp' hs
    have hn' : a∉nonannularPrimitiveTupleSubset B hc h SP j := fun hn => Set.disjoint_left.mp hpn hp' hn
    simp only [hp',hs',hn',ite_true,ite_false,add_zero]
  · have hs' : a∈simpleCyclicTupleSubset B hc h j := hs
    have hp' : a∉parabolicTupleSubset B h j := fun hp => Set.disjoint_left.mp hps hp hs'
    have hn' : a∉nonannularPrimitiveTupleSubset B hc h SP j := fun hn => Set.disjoint_left.mp hsn hs' hn
    simp only [hp',hs',hn',ite_true,ite_false,zero_add,add_zero]
  · have hp' : a∉parabolicTupleSubset B h j := fun hp => Set.disjoint_left.mp hpn hp hn
    have hs' : a∉simpleCyclicTupleSubset B hc h j := fun hs => Set.disjoint_left.mp hsn hs hn
    simp only [hp',hs',hn,ite_true,ite_false,zero_add]

/-- The same deterministic identity on the actual oriented frame quotient. -/
theorem quotient_three_support_partition (R : ℝ) (j : ℕ) (hj : 0<j)
    (f : (Fin j → PSL2) → ℝ≥0∞) (fr : FrameBundle (sourceGroup B.surface h)) :
    quotientTupleSum (sourceGroup B.surface h) R j univ (univTupleSubset_invariant _ j) f fr =
      quotientTupleSum (sourceGroup B.surface h) R j (parabolicTupleSubset B h j)
        (parabolicTupleSubset_invariant B h j) f fr+
      quotientTupleSum (sourceGroup B.surface h) R j (simpleCyclicTupleSubset B hc h j)
        (simpleCyclicTupleSubset_invariant B hc h j) f fr+
      quotientTupleSum (sourceGroup B.surface h) R j (nonannularPrimitiveTupleSubset B hc h SP j)
        (nonannularPrimitiveTupleSubset_invariant B hc h SP j) f fr := by
  induction fr using Quotient.inductionOn with
  | h x => exact tuple_three_support_partition B hc h SP R j hj f x

/-- Exact unnormalized frame integral split. Both orientations remain
inside each cyclic primitive catalogue; no orientation factor is added. -/
theorem frame_integral_three_support_partition (R : ℝ) (j : ℕ) (hj : 0<j)
    (f : (Fin j → PSL2) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ fr, quotientTupleSum (sourceGroup B.surface h) R j univ
      (univTupleSubset_invariant _ j) f fr ∂frameMeasure (sourceGroup B.surface h)) =
    (∫⁻ fr, quotientTupleSum (sourceGroup B.surface h) R j (parabolicTupleSubset B h j)
      (parabolicTupleSubset_invariant B h j) f fr ∂frameMeasure (sourceGroup B.surface h))+
    (∫⁻ fr, quotientTupleSum (sourceGroup B.surface h) R j (simpleCyclicTupleSubset B hc h j)
      (simpleCyclicTupleSubset_invariant B hc h j) f fr ∂frameMeasure (sourceGroup B.surface h))+
    (∫⁻ fr, quotientTupleSum (sourceGroup B.surface h) R j (nonannularPrimitiveTupleSubset B hc h SP j)
      (nonannularPrimitiveTupleSubset_invariant B hc h SP j) f fr ∂frameMeasure (sourceGroup B.surface h)) := by
  have hp := measurable_quotientTupleSum (sourceGroup B.surface h) R j
    (parabolicTupleSubset B h j) (parabolicTupleSubset_invariant B h j) f hf
  have hs := measurable_quotientTupleSum (sourceGroup B.surface h) R j
    (simpleCyclicTupleSubset B hc h j) (simpleCyclicTupleSubset_invariant B hc h j) f hf
  simp_rw [quotient_three_support_partition B hc h SP R j hj f]
  have hps : Measurable (fun fr =>
      quotientTupleSum (sourceGroup B.surface h) R j (parabolicTupleSubset B h j)
        (parabolicTupleSubset_invariant B h j) f fr+
      quotientTupleSum (sourceGroup B.surface h) R j (simpleCyclicTupleSubset B hc h j)
        (simpleCyclicTupleSubset_invariant B hc h j) f fr) := hp.add hs
  rw [lintegral_add_left hps,lintegral_add_left hp]

end WP.V5.Stage1.PositiveTupleSplit
