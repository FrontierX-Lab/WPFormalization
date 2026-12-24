import Papers.WP.Proof.Geometry.ActualCoreAtDepth
import Papers.WP.Proof.Geometry.ActualIdealCornerStrips

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric Filter
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicCusps WP.Geometry.EuclideanConvexFan
open WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

namespace WP.Geometry.HyperbolicDirichlet

/-- Original ideal vertices, as a subtype of the original complete cyclic enumeration. -/
abbrev ActualIdealIndex (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (o : ℍ) (F : Finset Γ) (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) :=
  {i : Fin (dirichletVertices Γ o F).card // ‖orderedDirichletVertex Γ o F hD i‖ = 1}

/-- The actual (not logarithmic) horoball threshold at depth δ. -/
def actualHorocycleHeight (q δ : ℝ) : ℝ := |q| / (2 * Real.sinh δ)

theorem actualHorocycleHeight_pos (q δ : ℝ) (hq : q ≠ 0) (hδ : 0 < δ) :
    0 < actualHorocycleHeight q δ :=
  div_pos (abs_pos.mpr hq) (mul_pos (by norm_num) (Real.sinh_pos_iff.mpr hδ))

/-- The exact true δ displacement level for both signed trace choices. -/
theorem actualHorocycleHeight_displacement (P A : SL(2, ℝ)) (q δ : ℝ)
    (hform : inFrame P A = unipotent q ∨ inFrame P A = -unipotent q)
    (hq : q ≠ 0) (hδ : 0 < δ) (z : ℍ) :
    dist z (A • z) = 2 * δ ↔ (P⁻¹ • z).im = actualHorocycleHeight q δ := by
  rw [parabolic_equal_displacement_coordinate_height P A q hform hq δ hδ z]
  change Real.log (P⁻¹ • z).im = Real.log (actualHorocycleHeight q δ) ↔ _
  constructor
  · exact fun h => Real.log_injOn_pos (P⁻¹ • z).im_pos
      (actualHorocycleHeight_pos q δ hq hδ) h
  · exact congrArg Real.log

/-- Finite positive bounds admit a uniform strictly smaller positive bound, including
an empty index type. -/
theorem exists_uniform_positive_bound {ι : Type*} [Finite ι] (r : ι → ℝ)
    (hr : ∀ i, 0 < r i) : ∃ ε : ℝ, 0 < ε ∧ ∀ i, ε < r i := by
  classical
  let := Fintype.ofFinite ι
  have aux (s : Finset ι) : ∃ ε : ℝ, 0 < ε ∧ ∀ i ∈ s, ε < r i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, by norm_num, by simp⟩
    | insert a s _ ih =>
      obtain ⟨ε, hε, he⟩ := ih
      have ha := hr a
      refine ⟨min ε (r a / 2), lt_min hε (by positivity), ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact (min_le_right _ _).trans_lt (by linarith [hr i])
      · exact (min_le_left _ _).trans_lt (he i hi)
  simpa using aux Finset.univ

/-- Actual signed primitive periods give one sufficiently small true depth. No ideal
vertex is required to exist. -/
theorem exists_uniform_horocycle_depth {ι : Type*} [Finite ι] (q Y : ι → ℝ)
    (hq : ∀ i, q i ≠ 0) (hY : ∀ i, 0 < Y i) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 8 ∧ ∀ i, Y i < actualHorocycleHeight (q i) δ := by
  have he (i : ι) : ∀ᶠ δ : ℝ in 𝓝 0, 2 * Real.sinh δ < |q i| / Y i := by
    have hc : ContinuousAt (fun δ : ℝ => 2 * Real.sinh δ) 0 :=
      continuousAt_const.mul Real.continuous_sinh.continuousAt
    exact hc.eventually_lt continuousAt_const (by simpa using div_pos (abs_pos.mpr (hq i)) (hY i))
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp (eventually_all.mpr he)
  let δ := min r (1 / 8) / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδr : δ < r := by dsimp [δ]; linarith [min_le_left r (1 / 8)]
  have hδe : δ < 1 / 8 := by dsimp [δ]; linarith [min_le_right r (1 / 8)]
  have hh := hs (show δ ∈ ball (0 : ℝ) r by simpa [abs_of_pos hδ] using hδr)
  refine ⟨δ, hδ, hδe, fun i => ?_⟩
  have hden : 0 < 2 * Real.sinh δ := mul_pos (by norm_num) (Real.sinh_pos_iff.mpr hδ)
  apply (lt_div_iff₀ hden).mpr
  have hi := (lt_div_iff₀ (hY i)).mp (hh i)
  simpa [mul_comm] using hi

/-- The closed actual high cap, in the whole Euclidean Klein plane. -/
def actualClosedCuspCap (P : SL(2, ℝ)) (Y : ℝ) : Set ℂ :=
  closure (klein '' {z : ℍ | Y ≤ (P⁻¹ • z).im})

/-- Genuine framed closed high caps shrink to their actual ideal pole. Uniformity is
in the whole horizontal line, not just in a bounded coordinate rectangle. -/
theorem exists_height_closed_cap_subset (P : SL(2, ℝ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ Y : ℝ, 0 < Y ∧ ∀ H : ℝ, Y < H →
      actualClosedCuspCap P H ⊆
        ball (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P) Complex.I) ε := by
  have hI : Complex.I ∈ closedBall (0 : ℂ) 1 := by simp
  obtain ⟨η, hη, hc⟩ := Metric.continuousWithinAt_iff.mp
    (continuousOn_kleinAction_closedDisk (Matrix.SpecialLinearGroup.mapGL ℝ P) Complex.I hI)
    (ε / 2) (by positivity)
  obtain ⟨Y, hY, hhigh⟩ := exists_height_klein_near_I η hη
  refine ⟨Y, hY, fun H hH => ?_⟩
  have hraw : klein '' {z : ℍ | H ≤ (P⁻¹ • z).im} ⊆
      closedBall (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P) Complex.I) (ε / 2) := by
    rintro _ ⟨z, hz, rfl⟩
    have hh := hc (by simpa using (klein_norm_lt_one (P⁻¹ • z)).le)
      (hhigh (P⁻¹ • z) (hH.trans_le hz))
    rw [kleinAction_klein] at hh
    change dist (klein (P • (P⁻¹ • z)))
      (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P) Complex.I) < ε / 2 at hh
    rw [smul_inv_smul] at hh
    exact mem_closedBall.mpr hh.le
  exact (closure_minimal hraw isClosed_closedBall).trans
    (closedBall_subset_ball (by linarith))

/-- Original center, all other original vertices, and all nonincident original closed
sides. This exclusion set is actual geometry, not supplied local-chart data. -/
def actualIdealForbidden (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (o : ℍ) (F : Finset Γ) (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) : Set ℂ :=
  {klein o} ∪ (⋃ j : {j : Fin (dirichletVertices Γ o F).card // j ≠ i},
    {orderedDirichletVertex Γ o F hD j}) ∪
      ⋃ j : {j : Fin (dirichletVertices Γ o F).card //
        j ≠ i ∧ finRotate (dirichletVertices Γ o F).card j ≠ i}, actualCyclicEdge Γ o F hD j

theorem isClosed_actualIdealForbidden (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) : IsClosed (actualIdealForbidden Γ o F hD i) := by
  classical
  apply IsClosed.union (IsClosed.union isClosed_singleton (isClosed_iUnion_of_finite fun _ =>
    isClosed_singleton))
  apply isClosed_iUnion_of_finite
  intro j
  change IsClosed (segment ℝ _ _)
  rw [segment_eq_image]
  exact (isCompact_Icc.image ((continuous_const.sub continuous_id).smul continuous_const |>.add
    (continuous_id.smul continuous_const))).isClosed

theorem vertex_notMem_actualIdealForbidden (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) :
    orderedDirichletVertex Γ o F hD i ∉ actualIdealForbidden Γ o F hD i := by
  rintro ((hc | hv) | he)
  · exact ordered_vertex_ne_center Γ o F hD i (sub_eq_zero.mpr (mem_singleton_iff.mp hc))
  · obtain ⟨j, hj⟩ := mem_iUnion.mp hv
    exact j.property (orderedDirichletVertex_injective Γ o F hD (mem_singleton_iff.mp hj)).symm
  · obtain ⟨j, hj⟩ := mem_iUnion.mp he
    have hs := (mem_extremePoints_iff_forall_segment.mp
      (orderedDirichletVertex_mem_extremePoints Γ o F hD i)).2
      _ (orderedDirichletVertex_mem_extremePoints Γ o F hD j).1
      _ (orderedDirichletVertex_mem_extremePoints Γ o F hD
        (finRotate (dirichletVertices Γ o F).card j)).1 hj
    rcases hs with hs | hs
    · exact j.property.1 (orderedDirichletVertex_injective Γ o F hD hs)
    · exact j.property.2 (orderedDirichletVertex_injective Γ o F hD hs)

/-- One positive Euclidean radius separates all actual ideal corners from their actual
forbidden geometry, and gives pairwise disjoint corner neighborhoods. -/
theorem exists_uniform_ideal_radius (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) :
    ∃ ε : ℝ, 0 < ε ∧
      (∀ i : ActualIdealIndex Γ o F hD,
        ball (orderedDirichletVertex Γ o F hD i) (3 * ε) ⊆ (actualIdealForbidden Γ o F hD i)ᶜ) ∧
      Pairwise (fun i j : ActualIdealIndex Γ o F hD => Disjoint
        (ball (orderedDirichletVertex Γ o F hD i) ε)
        (ball (orderedDirichletVertex Γ o F hD j) ε)) := by
  classical
  have he (i : ActualIdealIndex Γ o F hD) : ∃ r : ℝ, 0 < r ∧
      ball (orderedDirichletVertex Γ o F hD i) r ⊆ (actualIdealForbidden Γ o F hD i)ᶜ :=
    Metric.mem_nhds_iff.mp ((isClosed_actualIdealForbidden Γ o F hD i).isOpen_compl.mem_nhds
      (vertex_notMem_actualIdealForbidden Γ o F hD i))
  choose r hr hs using he
  obtain ⟨ε, hε, hsmall⟩ := exists_uniform_positive_bound (fun i => r i / 3)
    (fun i => div_pos (hr i) (by norm_num))
  have hsub (i : ActualIdealIndex Γ o F hD) :
      ball (orderedDirichletVertex Γ o F hD i) (3 * ε) ⊆ (actualIdealForbidden Γ o F hD i)ᶜ := by
    exact (ball_subset_ball (by have := hsmall i; linarith)).trans (hs i)
  refine ⟨ε, hε, hsub, fun i j hij => ?_⟩
  apply disjoint_left.mpr
  intro x hxi hxj
  have hdist : dist (orderedDirichletVertex Γ o F hD j)
      (orderedDirichletVertex Γ o F hD i) < 3 * ε := by
    have := dist_triangle (orderedDirichletVertex Γ o F hD j) x
      (orderedDirichletVertex Γ o F hD i)
    rw [dist_comm (orderedDirichletVertex Γ o F hD j) x] at this
    have hi := mem_ball.mp hxi
    have hj := mem_ball.mp hxj
    linarith
  apply hsub i hdist
  exact Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨j.val, fun he => hij (Subtype.ext he.symm)⟩,
    mem_singleton _⟩))

/-- Every original ideal vertex receives a genuine primitive signed cusp frame. Empty
ideal index types are allowed. -/
theorem exists_actual_ideal_frame_family (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ)
    (ho : OrbitSurface.projection Γ o ∈ deepParabolicTruncation Γ (1 / 8)) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) :
    ∃ (γ : ActualIdealIndex Γ o F hD → Γ) (P : ActualIdealIndex Γ o F hD → SL(2, ℝ))
      (q : ActualIdealIndex Γ o F hD → ℝ), ∀ i,
      γ i ∈ finiteMeetingPrimitiveLifts Γ hf o ho ∧ q i ≠ 0 ∧
      (inFrame (P i) (γ i) = unipotent (q i) ∨ inFrame (P i) (γ i) = -unipotent (q i)) ∧
      orderedDirichletVertex Γ o F hD i =
        kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (P i)) Complex.I := by
  classical
  choose γ hγ P q hq hform hpole using fun i : ActualIdealIndex Γ o F hD =>
    exists_actual_ideal_vertex_cusp Γ hf o ho F hD i i.property
  exact ⟨γ, P, q, fun i => ⟨hγ i, hq i, hform i, hpole i⟩⟩

/-- A threshold constructed by the proved original two-neighbor high-strip theorem. -/
def actualIdealStripThreshold (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) (P : SL(2, ℝ))
    (hpole : orderedDirichletVertex Γ o F hD i =
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P) Complex.I) : ℝ :=
  Classical.choose (exists_ideal_corner_high_strip Γ hf o F hD i P hpole).2

theorem actualIdealStripThreshold_spec (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) (P : SL(2, ℝ))
    (hpole : orderedDirichletVertex Γ o F hD i =
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P) Complex.I) :
    0 < actualIdealStripThreshold Γ hf o F hD i P hpole ∧ ∀ z : ℍ,
      actualIdealStripThreshold Γ hf o F hD i P hpole < (P⁻¹ • z).im →
        (z ∈ dirichletCell Γ o ↔ idealCornerLeft Γ o F hD i P ≤ (P⁻¹ • z).re ∧
          (P⁻¹ • z).re ≤ idealCornerRight Γ o F hD i P) :=
  Classical.choose_spec (exists_ideal_corner_high_strip Γ hf o F hD i P hpole).2

/-- Uniform actual-depth cuts above every true strip threshold, with disjoint closed
caps avoiding all original forbidden geometry. The cusp frames are arbitrary genuine
coordinate choices satisfying their produced pole equations. -/
theorem exists_actual_uniform_ideal_cuts (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (P : ActualIdealIndex Γ o F hD → SL(2, ℝ)) (q : ActualIdealIndex Γ o F hD → ℝ)
    (hq : ∀ i, q i ≠ 0)
    (hpole : ∀ i : ActualIdealIndex Γ o F hD, orderedDirichletVertex Γ o F hD i =
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (P i)) Complex.I) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 8 ∧
      (∀ i : ActualIdealIndex Γ o F hD, actualIdealStripThreshold Γ hf o F hD i (P i) (hpole i) <
        actualHorocycleHeight (q i) δ) ∧
      (∀ i, ∀ z : ℍ, actualHorocycleHeight (q i) δ ≤ ((P i)⁻¹ • z).im →
        (z ∈ dirichletCell Γ o ↔ idealCornerLeft Γ o F hD i (P i) ≤ ((P i)⁻¹ • z).re ∧
          ((P i)⁻¹ • z).re ≤ idealCornerRight Γ o F hD i (P i))) ∧
      (∀ i, Disjoint (actualClosedCuspCap (P i) (actualHorocycleHeight (q i) δ))
        (actualIdealForbidden Γ o F hD i)) ∧
      Pairwise (fun i j => Disjoint (actualClosedCuspCap (P i) (actualHorocycleHeight (q i) δ))
        (actualClosedCuspCap (P j) (actualHorocycleHeight (q j) δ))) := by
  classical
  obtain ⟨ε, hε, havoid, hdisj⟩ := exists_uniform_ideal_radius Γ o F hD
  let Y (i : ActualIdealIndex Γ o F hD) :=
    actualIdealStripThreshold Γ hf o F hD i (P i) (hpole i)
  have hY (i : ActualIdealIndex Γ o F hD) : 0 < Y i :=
    (actualIdealStripThreshold_spec Γ hf o F hD i (P i) (hpole i)).1
  have hstrip (i : ActualIdealIndex Γ o F hD) :=
    (actualIdealStripThreshold_spec Γ hf o F hD i (P i) (hpole i)).2
  choose H hH hcap using fun i => exists_height_closed_cap_subset (P i) ε hε
  obtain ⟨δ, hδ, hδe, hhigh⟩ := exists_uniform_horocycle_depth q (fun i => max (Y i) (H i)) hq
    (fun i => lt_max_of_lt_left (hY i))
  have hc (i : ActualIdealIndex Γ o F hD) :
      actualClosedCuspCap (P i) (actualHorocycleHeight (q i) δ) ⊆
      ball (orderedDirichletVertex Γ o F hD i) ε := by
    rw [hpole i]
    exact hcap i _ ((le_max_right _ _).trans_lt (hhigh i))
  refine ⟨δ, hδ, hδe, (fun i => (le_max_left _ _).trans_lt (hhigh i)),
    (fun i z hz => hstrip i z
    (((le_max_left _ _).trans_lt (hhigh i)).trans_le hz)), ?_, ?_⟩
  · intro i
    exact disjoint_left.mpr fun x hx hxF => havoid i
      ((ball_subset_ball (by linarith)) (hc i hx)) hxF
  · intro i j hij
    exact (hdisj hij).mono (hc i) (hc j)

end WP.Geometry.HyperbolicDirichlet
