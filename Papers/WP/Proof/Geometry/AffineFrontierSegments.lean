import Papers.WP.Proof.Geometry.CollinearExtremeSegment
import Papers.WP.Proof.Geometry.AffineSupportingFaces

noncomputable section
open Set Metric Topology
open WP.Geometry.FiniteHalfspaces

namespace WP.Geometry.PlanarFaces

variable {ι : Type*}

theorem isClosed_affineRegion [Finite ι] (f : ι → ℂ →ᴬ[ℝ] ℝ) :
    IsClosed (affineRegion f) := by
  have he : affineRegion f = ⋂ i, (f i) ⁻¹' Iic 0 := by ext x; simp [affineRegion]
  rw [he]
  exact isClosed_iInter fun i => isClosed_Iic.preimage (f i).continuous

/-- At a real frontier point of a finite affine intersection, at least one nonconstant
original constraint is active.  Identically-zero/redundant constraints cannot witness this. -/
theorem exists_nonconstant_contact_at_frontier [Finite ι] (f : ι → ℂ →ᴬ[ℝ] ℝ)
    {x : ℂ} (hx : x ∈ frontier (affineRegion f)) :
    ∃ i, (f i).contLinear ≠ 0 ∧ x ∈ affineContact f i := by
  have hxr : x ∈ affineRegion f := (isClosed_affineRegion f).frontier_subset hx
  by_contra hn
  have hstrict (i : ι) (hi : (f i).contLinear ≠ 0) : f i x < 0 :=
    lt_of_le_of_ne (hxr i) (by intro hz; exact hn ⟨i, hi, hxr, hz⟩)
  have hevent : ∀ᶠ y in 𝓝 x, ∀ i, (f i).contLinear ≠ 0 → f i y < 0 := by
    rw [Filter.eventually_all]
    intro i
    by_cases hi : (f i).contLinear = 0
    · exact Filter.Eventually.of_forall fun _ hnz => (hnz hi).elim
    · exact ((f i).continuous.continuousAt.eventually (gt_mem_nhds (hstrict i hi))).mono
        fun _ hy _ => hy
  have hreg : ∀ᶠ y in 𝓝 x, y ∈ affineRegion f := hevent.mono fun y hy i => by
    by_cases hi : (f i).contLinear = 0
    · have heq := (f i).contLinear_map_vsub y x
      rw [hi] at heq
      change 0 = f i y - f i x at heq
      have hh : f i y = f i x := sub_eq_zero.mp heq.symm
      rw [hh]
      exact hxr i
    · exact (hy i hi).le
  exact (mem_frontier_iff_notMem_interior hxr).mp hx
    (mem_interior_iff_mem_nhds.mpr hreg)

/-- Each nonempty nonconstant contact is constructed as a true supporting frontier segment
with endpoints among the actual extreme points of the original full region. -/
theorem exists_affineContact_segment (f : ι → ℂ →ᴬ[ℝ] ℝ)
    (hcompact : IsCompact (affineRegion f)) (i : ι) (hi : (f i).contLinear ≠ 0)
    (hn : (affineContact f i).Nonempty) :
    ∃ a b : ℂ, a ∈ (affineRegion f).extremePoints ℝ ∧
      b ∈ (affineRegion f).extremePoints ℝ ∧ affineContact f i = segment ℝ a b := by
  have hK : IsCompact (affineContact f i) :=
    hcompact.inter_right (isClosed_eq (f i).continuous continuous_const)
  obtain ⟨a, b, ha, hb, he⟩ := compact_convex_collinear_eq_segment _ hK hn
    (convex_affineContact f i) (collinear_affineContact f i hi)
  exact ⟨a, b, (isExtreme_affineContact f i).extremePoints_subset_extremePoints ha,
    (isExtreme_affineContact f i).extremePoints_subset_extremePoints hb, he⟩

/-- A genuine finite supporting-segment cover of the entire frontier, constructed from the
original constraints.  Singleton contacts and redundant duplicate segments are retained. -/
theorem exists_finite_affine_frontier_cover [Finite ι] (f : ι → ℂ →ᴬ[ℝ] ℝ)
    (hcompact : IsCompact (affineRegion f)) :
    ∃ J : Finset ι, ∃ a b : J → ℂ,
      frontier (affineRegion f) = ⋃ j : J, segment ℝ (a j) (b j) ∧
      ∀ j : J, (f j).contLinear ≠ 0 ∧ affineContact f j = segment ℝ (a j) (b j) ∧
        a j ∈ (affineRegion f).extremePoints ℝ ∧ b j ∈ (affineRegion f).extremePoints ℝ ∧
        segment ℝ (a j) (b j) ⊆ frontier (affineRegion f) ∧
        (a j ≠ b j → Disjoint (openSegment ℝ (a j) (b j))
          ((affineRegion f).extremePoints ℝ)) := by
  classical
  let := Fintype.ofFinite ι
  let J : Finset ι := Finset.univ.filter fun i =>
    (f i).contLinear ≠ 0 ∧ (affineContact f i).Nonempty
  have hj (j : J) : (f j).contLinear ≠ 0 ∧ (affineContact f j).Nonempty := by
    simpa only [J, Finset.mem_filter, Finset.mem_univ, true_and] using j.2
  choose a b ha hb he using fun j : J =>
    exists_affineContact_segment f hcompact j (hj j).1 (hj j).2
  refine ⟨J, a, b, ?_, ?_⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨i, hi, hxi⟩ := exists_nonconstant_contact_at_frontier f hx
      have hiJ : i ∈ J := by
        simp only [J, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hi, x, hxi⟩
      apply mem_iUnion.mpr
      refine ⟨⟨i, hiJ⟩, ?_⟩
      rw [← he]
      exact hxi
    · intro hx
      obtain ⟨j, hxj⟩ := mem_iUnion.mp hx
      rw [← he] at hxj
      exact affineContact_subset_frontier f j (hj j).1 hxj
  · intro j
    refine ⟨(hj j).1, he j, ha j, hb j, ?_, ?_⟩
    · rw [← he j]
      exact affineContact_subset_frontier f j (hj j).1
    · exact fun hne => openSegment_disjoint_extremes _ (ha j).1 (hb j).1 hne

end WP.Geometry.PlanarFaces
