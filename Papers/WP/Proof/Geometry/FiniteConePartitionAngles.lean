import Papers.WP.Proof.Geometry.ProperConeAngleIntervals
import Papers.WP.Proof.Geometry.PlanarConeLinkBoundary
import Mathlib.MeasureTheory.Measure.NullMeasurable

noncomputable section
open Set MeasureTheory InnerProductGeometry
open WP.Geometry.CircularSectors WP.Geometry.EuclideanConvexFan WP.Geometry.CornerCones

namespace WP.Geometry.ConeAnglePartitions

/-- A genuine common direction of two interior-disjoint pointed cones has only one of
the first cone's two principal endpoint parameters. The wrap cut does not add a ray. -/
theorem coneAngleSet_inter_subset_endpoints (a b c d : ℂ)
    (hab : 0 < cross a b) (hcd : 0 < cross c d)
    (hd : Disjoint (interior (positiveCone a b)) (interior (positiveCone c d))) :
    coneAngleSet a b ∩ coneAngleSet c d ⊆ {a.arg, b.arg} := by
  rintro θ ⟨hθ, hθ'⟩
  have hray := shared_cone_direction_eq_generator a b c d (Complex.exp (θ * Complex.I))
    hab hcd hd ⟨hθ.2, hθ'.2⟩ (Complex.exp_ne_zero _)
  rcases hray with ⟨r, hr, he⟩ | ⟨r, hr, he⟩
  · left
    have hh := congrArg Complex.arg he
    rw [principal_arg_exp θ hθ.1, Complex.real_smul, Complex.arg_real_mul _ hr] at hh
    exact hh
  · right
    have hh := congrArg Complex.arg he
    rw [principal_arg_exp θ hθ.1, Complex.real_smul, Complex.arg_real_mul _ hr] at hh
    exact hh

theorem coneAngleSet_aedisjoint (a b c d : ℂ)
    (hab : 0 < cross a b) (hcd : 0 < cross c d)
    (hd : Disjoint (interior (positiveCone a b)) (interior (positiveCone c d))) :
    AEDisjoint volume (coneAngleSet a b) (coneAngleSet c d) :=
  measure_mono_null (coneAngleSet_inter_subset_endpoints a b c d hab hcd hd)
    (((Set.finite_singleton b.arg).insert a.arg).measure_zero volume)

/-- Genuine all-direction cone coverage yields the entire actual half-open angle turn. -/
theorem coneAngleSets_cover {ι : Type*} (a b : ι → ℂ)
    (hc : (⋃ i, positiveCone (a i) (b i)) = univ) :
    (⋃ i, coneAngleSet (a i) (b i)) = Ioc (-Real.pi) Real.pi := by
  ext θ
  constructor
  · intro h
    obtain ⟨i, hi⟩ := mem_iUnion.mp h
    exact hi.1
  · intro hθ
    have hx : Complex.exp (θ * Complex.I) ∈ ⋃ i, positiveCone (a i) (b i) := by
      rw [hc]
      trivial
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i, hθ, hi⟩

/-- The real ordinary angles in a true finite full cone partition sum to one full turn.
No ordering, adjacency, winding or desired-angle sum is an input. -/
theorem finite_cone_angles_sum_two_pi {ι : Type*} [Fintype ι] (a b : ι → ℂ)
    (hab : ∀ i, 0 < cross (a i) (b i))
    (hc : (⋃ i, positiveCone (a i) (b i)) = univ)
    (hd : Pairwise (fun i j => Disjoint (interior (positiveCone (a i) (b i)))
      (interior (positiveCone (a j) (b j))))) :
    ∑ i, angle (a i) (b i) = 2 * Real.pi := by
  have hmeasure : volume (Ioc (-Real.pi) Real.pi) =
      ∑ i, volume (coneAngleSet (a i) (b i)) := by
    rw [← coneAngleSets_cover a b hc,
      measure_iUnion₀ (fun i j hij => coneAngleSet_aedisjoint _ _ _ _ (hab i) (hab j) (hd hij))
        (fun i => (measurableSet_coneAngleSet (hab i)).nullMeasurableSet), tsum_fintype]
  simp_rw [volume_coneAngleSet (hab _)] at hmeasure
  rw [Real.volume_Ioc, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => angle_nonneg (a i) (b i))]
    at hmeasure
  have hsum : 0 ≤ ∑ i, angle (a i) (b i) := Finset.sum_nonneg fun i _ => angle_nonneg _ _
  have hh := congrArg ENNReal.toReal hmeasure
  rw [ENNReal.toReal_ofReal (show 0 ≤ Real.pi - -Real.pi by linarith [Real.pi_pos]),
    ENNReal.toReal_ofReal hsum] at hh
  linarith

end WP.Geometry.ConeAnglePartitions
