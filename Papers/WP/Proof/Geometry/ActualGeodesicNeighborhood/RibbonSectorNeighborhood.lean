import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.RibbonSectorFibres

/-! A finite vertex fan fills a genuine ball using bounded longitudinal
and radial parameters. Every positive level misses all of its original
spine rays. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Metric Topology

namespace WP.V5.Stage1.GeodesicNeighborhood

open WP.Geometry.EuclideanConvexFan WP.Geometry.CircularSectors

/-- A positive half-corner lies strictly between consecutive original rays. -/
theorem cyclic_ribbon_halfCorner_avoids_spine {n : ℕ} (hn : 2 ≤ n)
    (a : Fin n → ℝ) (hOrd : StrictMono a)
    (hWidth : ∀ i, a i < a ⟨0, by omega⟩ + 2 * Real.pi)
    (i j : Fin n) (b : Bool) {s r l : ℝ} (hs : 0 ≤ s) (hr : 0 < r) (hl : 0 ≤ l) :
    ribbonHalfCorner a i b s r ≠ l • unitRay (a j) := by
  intro he
  have hGap := cyclic_angle_gap hn a hOrd hWidth i
  obtain ⟨t,ht,k,hk,hK⟩ := ribbonHalfCorner_phase a i hGap.1 hGap.2 b hs hr
  let a₀ := a ⟨0,by omega⟩
  have hEnd : cyclicSectorEnd a i ≤ a₀ + 2 * Real.pi := by
    unfold cyclicSectorEnd
    split_ifs with h
    · exact (hWidth ⟨i.val+1,h⟩).le
    · rfl
  have ha₀ (k : Fin n) : a₀ ≤ a k := hOrd.monotone (by exact Nat.zero_le _)
  have ht' : t ∈ Ico a₀ (a₀+2*Real.pi) :=
    ⟨(ha₀ i).trans ht.1.le,ht.2.trans_le hEnd⟩
  have hj' : a j ∈ Ico a₀ (a₀+2*Real.pi) := ⟨ha₀ j,hWidth j⟩
  have hPhase := phase_eq_of_smul_ray_eq ht' hj' hk hl (hK.symm.trans he)
  rcases le_or_gt j i with hj | hj
  · exact (not_lt_of_ge (hOrd.monotone hj)) (hPhase ▸ ht.1)
  · exact (not_lt_of_ge (cyclicEnd_le_next_index a hOrd hj)) (hPhase ▸ ht.2)

/-- All half-corners of a sorted actual fan cover one ball with uniformly
bounded radial and longitudinal parameters, for any positive bounds. -/
theorem cyclic_ribbon_halfCorners_small_ball {n : ℕ} (hn : 2 ≤ n)
    (a : Fin n → ℝ) (hOrd : StrictMono a)
    (hWidth : ∀ i, a i < a ⟨0, by omega⟩ + 2 * Real.pi)
    (S R : ℝ) (hS : 0 < S) (hR : 0 < R) :
    ∃ ε > 0, ∀ z ∈ ball (0 : ℂ) ε, ∃ (i : Fin n) (b : Bool) (s r : ℝ),
      0 ≤ s ∧ s < S ∧ 0 ≤ r ∧ r < R ∧ z = ribbonHalfCorner a i b s r := by
  classical
  let u (i : Fin n) (b : Bool) := unitRay (if b then cyclicSectorEnd a i else a i)
  let v (i : Fin n) := unitRay ((a i + cyclicSectorEnd a i) / 2)
  have hCross (i : Fin n) (b : Bool) : cross (u i b) (v i) ≠ 0 := by
    obtain ⟨h₁,h₂⟩ := cyclic_angle_gap hn a hOrd hWidth i
    obtain ⟨hL,hR⟩ := oriented_corner_midpoint h₁ h₂
    cases b
    · exact hL.ne'
    · change cross (unitRay (cyclicSectorEnd a i)) (v i) ≠ 0
      rw [cross_swap,neg_ne_zero]
      exact hR.ne'
  let E (p : Fin n × Bool) := cornerLinearHomeomorph (u p.1 p.2) (v p.1) (hCross p.1 p.2)
  have hE₀ (p : Fin n × Bool) : (E p).symm 0 = (0,0) := by
    apply (E p).injective
    rw [Homeomorph.apply_symm_apply]
    change (0 : ℂ) = (0 : ℝ) • u p.1 p.2 + (0 : ℝ) • v p.1
    simp
  let V (p : Fin n × Bool) := (E p).symm ⁻¹' (Iio S ×ˢ Iio R)
  have hV (p : Fin n × Bool) : IsOpen (V p) :=
    (isOpen_Iio.prod isOpen_Iio).preimage (E p).symm.continuous
  have hV₀ (p : Fin n × Bool) : (0 : ℂ) ∈ V p := by
    change (E p).symm 0 ∈ Iio S ×ˢ Iio R
    rw [hE₀]
    exact ⟨hS,hR⟩
  have hOpen : IsOpen (⋂ p, V p) := isOpen_iInter_of_finite hV
  obtain ⟨ε,hε,hBall⟩ := (Metric.isOpen_iff.mp hOpen) 0 (mem_iInter.mpr hV₀)
  refine ⟨ε,hε,?_⟩
  intro z hz
  have hzCover : z ∈ ⋃ i, positiveCone (u i false) (v i) ∪ positiveCone (v i) (u i true) := by
    rw [show (⋃ i, positiveCone (u i false) (v i) ∪ positiveCone (v i) (u i true)) = univ
      from cyclic_midpoint_cones_cover_plane hn a hOrd hWidth]
    exact mem_univ z
  obtain ⟨i,hi⟩ := mem_iUnion.mp hzCover
  have finish (b : Bool) (s r : ℝ) (hs : 0 ≤ s) (hr : 0 ≤ r)
      (he : E (i,b) (s,r) = z) :
      ∃ (i : Fin n) (b : Bool) (s r : ℝ),
        0 ≤ s ∧ s < S ∧ 0 ≤ r ∧ r < R ∧ z = ribbonHalfCorner a i b s r := by
    have hb := mem_iInter.mp (hBall hz) (i,b)
    change (E (i,b)).symm z ∈ Iio S ×ˢ Iio R at hb
    rw [←he,Homeomorph.symm_apply_apply] at hb
    exact ⟨i,b,s,r,hs,hb.1,hr,hb.2,he.symm⟩
  rcases hi with hL | hR
  · obtain ⟨s,r,hs,hr,he⟩ := hL
    exact finish false s r hs hr he.symm
  · obtain ⟨r,s,hr,hs,he⟩ := hR
    exact finish true s r hs hr (by exact (add_comm _ _).trans he.symm)

end WP.V5.Stage1.GeodesicNeighborhood
