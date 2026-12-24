import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.RibbonVertexSector

/-! Distinct actual angular sectors meet only along original spine rays.
A positive-level point determines its original sector and, within that
sector, the written seam is its only twofold half-corner representation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function

namespace WP.V5.Stage1.GeodesicNeighborhood

open WP.Geometry.EuclideanConvexFan WP.Geometry.CircularSectors

private theorem unitRay_norm (a : ℝ) : ‖unitRay a‖ = 1 := by
  rw [unitRay,Complex.norm_exp]
  simp [Complex.mul_re]

/-- Positive radii and an interval shorter than a full turn fix the
literal unwrapped angles. -/
theorem unitRay_injOn_unwrapped (a : ℝ) :
    InjOn unitRay (Ico a (a + 2 * Real.pi)) := by
  intro s hs t ht he
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  have hEq : s = t + (n : ℝ) * (2 * Real.pi) := by
    have h := congrArg Complex.im hn
    norm_num [Complex.mul_im,Complex.mul_re] at h
    exact h
  have hπ : 0 < 2 * Real.pi := by positivity
  have hs₀ : a ≤ s := hs.1
  have hs₁ : s < a + 2 * Real.pi := hs.2
  have ht₀ : a ≤ t := ht.1
  have ht₁ : t < a + 2 * Real.pi := ht.2
  have hn0 : n = 0 := by
    rcases lt_trichotomy n 0 with h | h | h
    · exfalso
      have hn' : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
      have hh := mul_le_mul_of_nonneg_right hn' hπ.le
      linarith only [hEq,hs₀,ht₁,hh]
    · exact h
    · exfalso
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      have hh := mul_le_mul_of_nonneg_right hn' hπ.le
      linarith only [hEq,ht₀,hs₁,hh]
  simpa only [hn0,Int.cast_zero,zero_mul,add_zero] using hEq

theorem cyclicEnd_le_next_index {n : ℕ} (a : Fin n → ℝ) (hOrd : StrictMono a)
    {i j : Fin n} (hij : i < j) : cyclicSectorEnd a i ≤ a j := by
  have h : i.val+1 < n := (Nat.succ_le_of_lt hij).trans_lt j.isLt
  rw [cyclicSectorEnd,dif_pos h]
  exact hOrd.monotone (Nat.succ_le_of_lt hij)

theorem phase_eq_of_smul_ray_eq {a s t r q : ℝ}
    (hs : s ∈ Ico a (a+2*Real.pi)) (ht : t ∈ Ico a (a+2*Real.pi))
    (hr : 0 < r) (hq : 0 ≤ q) (he : r • unitRay s = q • unitRay t) : s = t := by
  have hR : r = q := by
    have hn := congrArg norm he
    simpa only [norm_smul,Real.norm_of_nonneg hr.le,Real.norm_of_nonneg hq,unitRay_norm,mul_one] using hn
  exact unitRay_injOn_unwrapped a hs ht
    ((smul_right_injective ℂ hr.ne') (hR.symm ▸ he))

/-- Two open angular gaps of the same real finite sorted fan cannot
contain the same positive-radius point. -/
theorem cyclic_ribbon_sector_index_unique {n : ℕ} (hn : 0 < n)
    (a : Fin n → ℝ) (hOrd : StrictMono a)
    (hWidth : ∀ i, a i < a ⟨0,hn⟩ + 2 * Real.pi)
    {i j : Fin n} {t s r q : ℝ} (ht : t ∈ Ioo (a i) (cyclicSectorEnd a i))
    (hs : s ∈ Ioo (a j) (cyclicSectorEnd a j)) (hr : 0 < r) (hq : 0 ≤ q)
    (he : r • unitRay t = q • unitRay s) : i = j := by
  let a₀ := a ⟨0,hn⟩
  have hEnd (c : Fin n) : cyclicSectorEnd a c ≤ a₀ + 2 * Real.pi := by
    unfold cyclicSectorEnd
    split_ifs with hc
    · exact (hWidth ⟨c.val+1,hc⟩).le
    · rfl
  have ht' : t ∈ Ico a₀ (a₀+2*Real.pi) :=
    ⟨(hOrd.monotone (show (⟨0,hn⟩ : Fin n) ≤ i from Nat.zero_le _)).trans ht.1.le,ht.2.trans_le (hEnd i)⟩
  have hs' : s ∈ Ico a₀ (a₀+2*Real.pi) :=
    ⟨(hOrd.monotone (show (⟨0,hn⟩ : Fin n) ≤ j from Nat.zero_le _)).trans hs.1.le,hs.2.trans_le (hEnd j)⟩
  have hPhase := phase_eq_of_smul_ray_eq ht' hs' hr hq he
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (not_lt_of_ge ((cyclicEnd_le_next_index a hOrd hij).trans hs.1.le)
      (hPhase ▸ ht.2)).elim
  · exact hij
  · exact (not_lt_of_ge ((cyclicEnd_le_next_index a hOrd hij).trans ht.1.le)
      (hPhase.symm ▸ hs.2)).elim

/-- A written midpoint half-corner, with the physical ray chosen at the
corresponding endpoint of the sector and its true midpoint seam. -/
def ribbonHalfCorner {n : ℕ} (a : Fin n → ℝ) (i : Fin n) (second : Bool) (s r : ℝ) : ℂ :=
  s • unitRay (if second then cyclicSectorEnd a i else a i) +
    r • unitRay ((a i + cyclicSectorEnd a i) / 2)

private theorem cross_add_first_local (x y z : ℂ) : cross (x+y) z = cross x z + cross y z := by
  simp only [cross,Complex.add_re,Complex.add_im]
  ring

theorem ribbonHalfCorner_phase {n : ℕ} (a : Fin n → ℝ) (i : Fin n)
    (h₁ : a i < cyclicSectorEnd a i) (h₂ : cyclicSectorEnd a i < a i + 2 * Real.pi)
    (second : Bool) {s r : ℝ} (hs : 0 ≤ s) (hr : 0 < r) :
    ∃ t ∈ Ioo (a i) (cyclicSectorEnd a i), ∃ l : ℝ, 0 < l ∧ ribbonHalfCorner a i second s r = l • unitRay t := by
  let A := a i
  let C := cyclicSectorEnd a i
  let B := (A+C)/2
  have hAB : A < B := by dsimp [B,A,C]; linarith only [h₁]
  have hBC : B < C := by dsimp [B,A,C]; linarith only [h₁]
  have hWidth₀ : B < A + Real.pi := by dsimp [B,A,C]; linarith only [h₂]
  have hWidth₁ : C < B + Real.pi := by dsimp [B,A,C]; linarith only [h₂]
  have hCross := oriented_corner_midpoint h₁ h₂
  cases second
  · have hM : ribbonHalfCorner a i false s r ∈ positiveCone (unitRay A) (unitRay B) :=
      ⟨s,r,hs,hr.le,rfl⟩
    rw [cone_eq_closedAngularSector hAB hWidth₀] at hM
    obtain ⟨l,hl,t,ht,he⟩ := hM
    have hNZ : cross (ribbonHalfCorner a i false s r) (unitRay A) ≠ 0 := by
      change cross (s • unitRay A + r • unitRay B) (unitRay A) ≠ 0
      rw [cross_add_first_local,cross_smul_left,cross_smul_left,WP.Geometry.EuclideanConvexFan.cross_self,mul_zero,zero_add,
        cross_swap (unitRay B) (unitRay A)]
      exact mul_ne_zero hr.ne' (neg_ne_zero.mpr hCross.1.ne')
    have hta : A < t := by
      apply lt_of_le_of_ne ht.1
      intro ht'
      exact hNZ (by rw [he,←ht',cross_smul_left,WP.Geometry.EuclideanConvexFan.cross_self,mul_zero])
    have hl' : 0 < l := hl.lt_of_ne fun hlz => hNZ (by rw [he,←hlz,zero_smul,cross_zero_left])
    exact ⟨t,⟨hta,ht.2.trans_lt hBC⟩,l,hl',he⟩
  · have hM : ribbonHalfCorner a i true s r ∈ positiveCone (unitRay B) (unitRay C) := by
      exact ⟨r,s,hr.le,hs,add_comm _ _⟩
    rw [cone_eq_closedAngularSector hBC hWidth₁] at hM
    obtain ⟨l,hl,t,ht,he⟩ := hM
    have hNZ : cross (ribbonHalfCorner a i true s r) (unitRay C) ≠ 0 := by
      change cross (s • unitRay C + r • unitRay B) (unitRay C) ≠ 0
      rw [cross_add_first_local,cross_smul_left,cross_smul_left,WP.Geometry.EuclideanConvexFan.cross_self,mul_zero,zero_add]
      exact mul_ne_zero hr.ne' hCross.2.ne'
    have htc : t < C := by
      apply lt_of_le_of_ne ht.2
      intro ht'
      exact hNZ (by rw [he,ht',cross_smul_left,WP.Geometry.EuclideanConvexFan.cross_self,mul_zero])
    have hl' : 0 < l := hl.lt_of_ne fun hlz => hNZ (by rw [he,←hlz,zero_smul,cross_zero_left])
    exact ⟨t,⟨hAB.trans_le ht.1,htc⟩,l,hl',he⟩

/-- Positive collar points determine a unique actual sector, and two
half-corners of that sector agree only on their literal common seam. -/
theorem cyclic_ribbon_halfCorner_fibres {n : ℕ} (hn : 2 ≤ n)
    (a : Fin n → ℝ) (hOrd : StrictMono a)
    (hWidth : ∀ i, a i < a ⟨0,by omega⟩ + 2 * Real.pi)
    (i j : Fin n) (b c : Bool) {s t r q : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hr : 0 < r) (hq : 0 < q)
    (he : ribbonHalfCorner a i b s r = ribbonHalfCorner a j c t q) :
    i = j ∧ r = q ∧ ((b = c ∧ s = t) ∨ (s = 0 ∧ t = 0)) := by
  have hi := cyclic_angle_gap hn a hOrd hWidth i
  have hj := cyclic_angle_gap hn a hOrd hWidth j
  obtain ⟨x,hx,l,hl,hL⟩ := ribbonHalfCorner_phase a i hi.1 hi.2 b hs hr
  obtain ⟨y,hy,m,hm,hM⟩ := ribbonHalfCorner_phase a j hj.1 hj.2 c ht hq
  have hij : i = j := cyclic_ribbon_sector_index_unique (show 0 < n by omega)
    a hOrd hWidth (r := l) (q := m) hx hy hl hm.le (hL.symm.trans (he.trans hM))
  subst j
  have hCross := oriented_corner_midpoint hi.1 hi.2
  refine ⟨rfl,?_⟩
  cases b <;> cases c
  · let E := cornerLinearHomeomorph (unitRay (a i))
      (unitRay ((a i+cyclicSectorEnd a i)/2)) hCross.1.ne'
    have he' : E (s,r) = E (t,q) := he
    have h := E.injective he'
    exact ⟨congrArg Prod.snd h,Or.inl ⟨rfl,congrArg Prod.fst h⟩⟩
  · obtain ⟨hs₀,ht₀,hrq⟩ := adjacent_corner_fibres hCross.1 hCross.2 hs ht he
    exact ⟨hrq,Or.inr ⟨hs₀,ht₀⟩⟩
  · obtain ⟨ht₀,hs₀,hqr⟩ := adjacent_corner_fibres hCross.1 hCross.2 ht hs he.symm
    exact ⟨hqr.symm,Or.inr ⟨hs₀,ht₀⟩⟩
  · have hc := hCross.2.ne'
    let E := cornerLinearHomeomorph (unitRay (cyclicSectorEnd a i))
      (unitRay ((a i+cyclicSectorEnd a i)/2)) (fun h => hc (by rwa [cross_swap,neg_eq_zero] at h))
    have he' : E (s,r) = E (t,q) := he
    have h := E.injective he'
    exact ⟨congrArg Prod.snd h,Or.inl ⟨rfl,congrArg Prod.fst h⟩⟩

end WP.V5.Stage1.GeodesicNeighborhood
