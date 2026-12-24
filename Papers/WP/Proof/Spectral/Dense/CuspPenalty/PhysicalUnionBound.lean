import Papers.WP.Proof.Spectral.Dense.CuspPenalty.PhysicalUnionCounts

/-! The Appendix R WP union bound for every actual proper penalized
geodesic region, including disconnected complements and all repeat
cuff incidences. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set MeasureTheory
open scoped BigOperators Classical ENNReal

namespace WP.V5.DenseGeometry
open WP WP.External WP.RandomGeometry
universe u v w z
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
  {g n : ℕ}

/-- The fixed physical cut rank bound and the four original small-rank
rows determine the six terms of the three-sector sum. -/
def physicalPenaltyCounts (u θ : ℝ) (X : G.Moduli g n (fun _ => 0)) : Fin 6 → ℝ≥0∞ :=
  ![largePhysicalPenaltyCount T (3*g+n-3) g u θ X,
    smallPhysicalPenaltyRowCount T 1 0 1 (g-1) u θ X,
    smallPhysicalPenaltyRowCount T 2 1 1 (g-1) u θ X,
    smallPhysicalPenaltyRowCount T 2 0 1 (g-2) u θ X,
    smallPhysicalPenaltyRowCount T 2 0 2 (g-2) u θ X,
    noComplementPhysicalPenaltyCount T (3*g+n-3) u θ X]

theorem physical_penalty_count_measurable (RG : MulticurveRestrictionGeometry G H T)
    (MI : MirzakhaniIntegration G H T) (u θ : ℝ) (i : Fin 6) :
    Measurable (fun X : G.Moduli g n (fun _ => 0) => physicalPenaltyCounts T u θ X i) := by
  fin_cases i
  · exact large_physical_penalty_count_measurable T RG MI _ _ _ _
  · exact small_physical_penalty_row_count_measurable T RG MI _ _ _ _ _ _
  · exact small_physical_penalty_row_count_measurable T RG MI _ _ _ _ _ _
  · exact small_physical_penalty_row_count_measurable T RG MI _ _ _ _ _ _
  · exact small_physical_penalty_row_count_measurable T RG MI _ _ _ _ _ _
  · exact no_complement_physical_penalty_count_measurable T RG MI _ _ _

/-- A proper marked geodesic region attains a ratio at most u on X. -/
def hasCheapMarkedPenaltyCut (β u : ℝ) : Set (G.Moduli g n (fun _ => 0)) :=
  {X | ∃ A : MarkedPenaltyCut T X, A.ratio β ≤ u}

theorem cheap_penalty_cut_classifies_count
    (RG : MulticurveRestrictionGeometry G H T) (hg : 1 ≤ g)
    (β u : ℝ) (hu : 0 < u) (hβu : 4*Real.pi*u ≤ β)
    {X : G.Moduli g n (fun _ => 0)} (A : MarkedPenaltyCut T X) (ha : A.ratio β ≤ u) :
    let θ := 2*Real.pi*u/(β-2*Real.pi*u)
    ∃ i : Fin 6, 1 ≤ physicalPenaltyCounts T u θ X i := by
  let θ := 2*Real.pi*u/(β-2*Real.pi*u)
  obtain ⟨hd,hθ,hLen,c,hc⟩ := A.cheap_sector β u hu hβu ha
  obtain ⟨hRank,hGenus,hLeaves,hTwo,hOther⟩ := A.finite_ranges
  have hOne := one_le_penalty_sector_count T RG A.genus A.leaves
    A.twoBoundaries A.otherBranches θ (4*Real.pi*u*(complexity A.genus A.rank:ℝ))
    X A.orbit A.geodesics A.orbit_mem c hLen
  by_cases hW : A.otherBranches=0
  · obtain ⟨hr,hh,hvg,hd'⟩ := A.no_complement_ranges hg hW
    have hR : 0 < A.leaves+2*A.twoBoundaries := by rw [←hr]; exact A.rank_pos
    rw [hd',hW,hr,hh] at hOne
    refine ⟨5,?_⟩
    change 1 ≤ noComplementPhysicalPenaltyCount T (3*g+n-3) u θ X
    unfold noComplementPhysicalPenaltyCount
    refine le_trans ?_ (Finset.single_le_sum (a:=A.leaves) (fun _ _ => zero_le)
      (Finset.mem_range.mpr (by omega)))
    refine le_trans ?_ (Finset.single_le_sum (a:=A.twoBoundaries) (fun _ _ => zero_le)
      (Finset.mem_range.mpr (by omega)))
    rw [ite_eq_left hR]
    exact hOne
  · have hw : 1 ≤ A.otherBranches := Nat.pos_of_ne_zero hW
    by_cases hR : 3 ≤ A.rank
    · refine ⟨0,?_⟩
      change 1 ≤ largePhysicalPenaltyCount T (3*g+n-3) g u θ X
      unfold largePhysicalPenaltyCount
      refine le_trans ?_ (Finset.single_le_sum (a:=A.rank) (fun _ _ => zero_le) (Finset.mem_Icc.mpr ⟨hR,hRank⟩))
      refine le_trans ?_ (Finset.single_le_sum (a:=A.genus) (fun _ _ => zero_le) (Finset.mem_range.mpr (by omega)))
      refine le_trans ?_ (Finset.single_le_sum (a:=A.leaves) (fun _ _ => zero_le) (Finset.mem_range.mpr (by omega)))
      refine le_trans ?_ (Finset.single_le_sum (a:=A.twoBoundaries) (fun _ _ => zero_le)
        (Finset.mem_range.mpr (by omega)))
      refine le_trans ?_ (Finset.single_le_sum (a:=A.otherBranches) (fun _ _ => zero_le)
        (Finset.mem_Icc.mpr ⟨hw,hOther⟩))
      rw [ite_eq_left hd]
      exact hOne
    · obtain ⟨hh,hv,hRows⟩ := A.small_boundary_ranges (by omega) hw hd
      have hRow (r l w₀ B : ℕ) (h₁ : A.rank=r) (h₂ : A.leaves=l) (h₃ : A.otherBranches=w₀)
          (hb : A.genus ≤ B) : 1 ≤ smallPhysicalPenaltyRowCount T r l w₀ B u θ X := by
        unfold smallPhysicalPenaltyRowCount
        refine le_trans ?_ (Finset.single_le_sum (a:=A.genus) (fun _ _ => zero_le)
          (Finset.mem_Icc.mpr ⟨hh,hb⟩))
        unfold complexity at hOne
        simpa only [h₁,h₂,hv,h₃] using hOne
      rcases hRows with hr₁ | hr₂ | hr₃ | hr₄
      · exact ⟨1,hRow 1 0 1 (g-1) hr₁.1 hr₁.2.1 hr₁.2.2.1 hr₁.2.2.2⟩
      · exact ⟨2,hRow 2 1 1 (g-1) hr₂.1 hr₂.2.1 hr₂.2.2.1 hr₂.2.2.2⟩
      · exact ⟨3,hRow 2 0 1 (g-2) hr₃.1 hr₃.2.1 hr₃.2.2.1 hr₃.2.2.2⟩
      · exact ⟨4,hRow 2 0 2 (g-2) hr₄.1 hr₄.2.1 hr₄.2.2.1 hr₄.2.2.2⟩

/-- The original probability of a proper marked region with penalized
ratio at most u is bounded by its true finite count, before taking
expectation of the six sector terms. -/
theorem cheap_marked_penalty_measure_le_counts
    (RG : MulticurveRestrictionGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (hg : 1 ≤ g) (β u : ℝ) (hu : 0 < u) (hβu : 4*Real.pi*u ≤ β) :
    let θ := 2*Real.pi*u/(β-2*Real.pi*u)
    wpProbability G g n (hasCheapMarkedPenaltyCut T β u) ≤
      ∑ i : Fin 6, ∫⁻ X, physicalPenaltyCounts T u θ X i ∂wpProbability G g n := by
  dsimp only
  let θ := 2*Real.pi*u/(β-2*Real.pi*u)
  have hm (i : Fin 6) : Measurable (fun X : G.Moduli g n (fun _ => 0) =>
      physicalPenaltyCounts T u θ X i) := physical_penalty_count_measurable T RG MI u θ i
  rw [←lintegral_finsetSum _ (fun i _ => hm i)]
  apply meas_le_lintegral₀ (Finset.measurable_sum _ (fun i _ => hm i)).aemeasurable
  intro X hX
  obtain ⟨A,ha⟩ := hX
  obtain ⟨i,hi⟩ := cheap_penalty_cut_classifies_count T RG hg β u hu hβu A ha
  exact hi.trans (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i))

end WP.V5.DenseGeometry
