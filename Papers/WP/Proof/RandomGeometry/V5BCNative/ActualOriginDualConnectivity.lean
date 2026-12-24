import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginOppositeContact

/-! Local neighborhoods of physical ideal triangles and their paired sides
give connectedness of the actual dual incidence relation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter
open scoped Topology
open WP.Geometry.EuclideanConvexFan

namespace WP.V5.Brownian.BC

private theorem continuous_chord_orient (a b : ℂ) : Continuous (fun p => orient a b p) := by
  unfold orient cross
  fun_prop

private theorem origin_triangle_cyclic_set (a b c : ℂ) :
    ({a,b,c} : Set ℂ) = {b,c,a} := by
  ext u
  simp [or_comm,or_left_comm]

private theorem origin_triangle_on_positive_side (a b c q : ℂ) (hABC : 0 < orient a b c)
    (hq : q ∈ convexHull ℝ ({a,b,c} : Set ℂ)) : 0 ≤ orient a b q := by
  apply convexHull_orient_nonneg a b _ _ q hq
  rintro u (rfl | rfl | rfl)
  · rw [orient_self_left]
  · rw [orient_self_right]
  · exact hABC.le

/-- Every finite point on the chord side of an actual ideal triangle lies
strictly between its original ideal endpoints. -/
theorem actual_ideal_triangle_side_in_open_chord (a b c q : ℂ)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hq : ‖q‖ < 1)
    (hABC : 0 < orient a b c)
    (hT : q ∈ convexHull ℝ ({a,b,c} : Set ℂ)) (hLine : orient a b q = 0) :
    q ∈ openSegment ℝ a b := by
  let D := orient a b c
  let s := orient c a q / D
  have hD : 0 < D := hABC
  have hBCA : orient b c a = D := (orient_cyclic _ _ _).symm
  have hCAB : orient c a b = D := orient_cyclic _ _ _
  have hT' : q ∈ convexHull ℝ ({b,c,a} : Set ℂ) := by
    rwa [←origin_triangle_cyclic_set]
  have hT'' : q ∈ convexHull ℝ ({c,a,b} : Set ℂ) := by
    rwa [←origin_triangle_cyclic_set]
  have hPos : 0 ≤ orient c a q := origin_triangle_on_positive_side c a b q (by rwa [hCAB]) hT''
  have hOther : 0 ≤ orient b c q := origin_triangle_on_positive_side b c a q (by rwa [hBCA]) hT'
  have hSum : orient c a q + orient a b q + orient b c q = D := by
    simp only [D,orient,cross,Complex.sub_re,Complex.sub_im]
    ring
  have hs₀ : 0 ≤ s := div_nonneg hPos hABC.le
  have hs₁ : s ≤ 1 :=
    (div_le_one hABC).mpr (by linarith only [hSum,hOther,hLine])
  have hFull :
      (1 - s - orient a b q / D) • a + s • b + (orient a b q / D) • c = q := by
    apply Complex.ext <;>
      simp only [Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul]
    all_goals
      dsimp only [s]
      field_simp [hD.ne']
      simp only [D,orient,cross,Complex.sub_re,Complex.sub_im]
      ring
  rw [hLine,zero_div,sub_zero,zero_smul,add_zero] at hFull
  have hsP : 0 < s := by
    apply lt_of_le_of_ne hs₀
    intro he
    rw [←he,sub_zero,one_smul,zero_smul,add_zero] at hFull
    exact hq.ne (hFull ▸ ha)
  have hsL : s < 1 := by
    apply lt_of_le_of_ne hs₁
    intro he
    rw [he,sub_self,zero_smul,one_smul,zero_add] at hFull
    exact hq.ne (hFull ▸ hb)
  exact ⟨1-s,s,sub_pos.mpr hsL,hsP,by ring,hFull⟩

/-- At a point strictly inside the paired physical side, the union of the
two true triangles contains a whole neighborhood. -/
theorem actual_paired_ideal_triangles_union_mem_nhds (a b c d q : ℂ)
    (hABC : 0 < orient a b c) (hBAD : 0 < orient b a d)
    (hq : q ∈ openSegment ℝ a b) :
    convexHull ℝ ({a,b,c} : Set ℂ) ∪ convexHull ℝ ({b,a,d} : Set ℂ) ∈ 𝓝 q := by
  let U := {u : ℂ | 0 < orient b c u ∧ 0 < orient c a u ∧
    0 < orient a d u ∧ 0 < orient d b u}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const (continuous_chord_orient b c)).inter
      ((isOpen_lt continuous_const (continuous_chord_orient c a)).inter
        ((isOpen_lt continuous_const (continuous_chord_orient a d)).inter
          (isOpen_lt continuous_const (continuous_chord_orient d b))))
  have hqU : q ∈ U := by
    obtain ⟨r,s,hr,hs,hrs,rfl⟩ := hq
    have hBC : 0 < orient b c a := (orient_cyclic a b c) ▸ hABC
    have hCA : 0 < orient c a b := (orient_cyclic c a b).symm ▸ hABC
    have hAD : 0 < orient a d b := (orient_cyclic b a d) ▸ hBAD
    have hDB : 0 < orient d b a := (orient_cyclic d b a).symm ▸ hBAD
    change 0 < orient b c (r • a + s • b) ∧ 0 < orient c a (r • a + s • b) ∧
      0 < orient a d (r • a + s • b) ∧ 0 < orient d b (r • a + s • b)
    simp only [orient_combo _ _ _ _ _ _ hrs,orient_self_left,orient_self_right,
      mul_zero,zero_add,add_zero,mul_pos hr hBC,mul_pos hs hCA,mul_pos hs hAD,mul_pos hr hDB,
      and_self]
  apply Filter.mem_of_superset (hU.mem_nhds hqU)
  intro u hu
  obtain ⟨hBC,hCA,hAD,hDB⟩ := hu
  by_cases hAB : 0 ≤ orient a b u
  · exact Or.inl (triangle_of_orient a b c u hABC hAB hBC.le hCA.le)
  · apply Or.inr (triangle_of_orient b a d u hBAD ?_ hAD.le hDB.le)
    rw [orient_reverse]
    exact neg_nonneg.mpr (le_of_not_ge hAB)

/-- Strict chord signs describe an open neighborhood contained in the
same original ideal triangle. -/
theorem actual_ideal_triangle_mem_nhds_of_strict_sides (a b c q : ℂ)
    (hABC : 0 < orient a b c) (hAB : 0 < orient a b q)
    (hBC : 0 < orient b c q) (hCA : 0 < orient c a q) :
    convexHull ℝ ({a,b,c} : Set ℂ) ∈ 𝓝 q := by
  let U := {u : ℂ | 0 < orient a b u ∧ 0 < orient b c u ∧ 0 < orient c a u}
  have hU : IsOpen U := (isOpen_lt continuous_const (continuous_chord_orient a b)).inter
    ((isOpen_lt continuous_const (continuous_chord_orient b c)).inter
      (isOpen_lt continuous_const (continuous_chord_orient c a)))
  exact Filter.mem_of_superset (hU.mem_nhds ⟨hAB,hBC,hCA⟩)
    (fun u hu => triangle_of_orient a b c u hABC hu.1.le hu.2.1.le hu.2.2.le)

private theorem open_chord_mem_ideal_triangle (a b c q : ℂ) (hq : q ∈ openSegment ℝ a b) :
    q ∈ convexHull ℝ ({a,b,c} : Set ℂ) := by
  apply (convexHull_mono (show ({a,b} : Set ℂ) ⊆ {a,b,c} from by
    rintro u (rfl | rfl) <;> simp))
  rw [convexHull_pair]
  exact openSegment_subset_segment ℝ a b hq

set_option maxHeartbeats 1600000 in
-- Each actual point in the union is handled by its oriented triangle or a paired open chord.
/-- A family of actual ideal triangles closed under side incidence has
an open union in the finite Klein disk. -/
theorem actual_origin_incidence_closed_triangle_union_open {ι : Type*}
    (T : ι → Set ℂ) (v : ι → Fin 3 → ℂ)
    (hT : ∀ i, T i = convexHull ℝ ({v i 0,v i 1,v i 2} : Set ℂ))
    (hNorm : ∀ i j, ‖v i j‖ = 1) (hPos : ∀ i, 0 < orient (v i 0) (v i 1) (v i 2))
    (hPair : ∀ i a b c, T i = convexHull ℝ ({a,b,c} : Set ℂ) →
      0 < orient a b c → ∃ j d, T j = convexHull ℝ ({b,a,d} : Set ℂ) ∧ 0 < orient b a d)
    (L : Set ι)
    (hInc : ∀ i ∈ L, ∀ j, ((T i ∩ T j) ∩ ball (0 : ℂ) 1).Nonempty → j ∈ L) :
    IsOpen {q : ℂ | q ∈ ball (0 : ℂ) 1 ∧ ∃ i ∈ L, q ∈ T i} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro q ⟨hq,i,hi,hqi⟩
  let B := ball (0 : ℂ) 1
  let O := {u : ℂ | u ∈ B ∧ ∃ j ∈ L, u ∈ T j}
  change O ∈ 𝓝 q
  have hBall : B ∈ 𝓝 q := isOpen_ball.mem_nhds hq
  have hNormQ : ‖q‖ < 1 := by simpa only [mem_ball,dist_zero_right] using hq
  have hAcross (a b c : ℂ) (hI : T i = convexHull ℝ ({a,b,c} : Set ℂ))
      (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hOri : 0 < orient a b c)
      (hSide : orient a b q = 0) : O ∈ 𝓝 q := by
    have hqC := actual_ideal_triangle_side_in_open_chord a b c q ha hb hNormQ hOri
      (hI ▸ hqi) hSide
    obtain ⟨j,d,hJ,hOpp⟩ := hPair i a b c hI hOri
    have hqJ : q ∈ T j := by
      rw [hJ]
      exact open_chord_mem_ideal_triangle b a d q (by rwa [openSegment_symm])
    have hJmem : j ∈ L := hInc i hi j ⟨q,⟨hqi,hqJ⟩,hq⟩
    have hN := actual_paired_ideal_triangles_union_mem_nhds a b c d q hOri hOpp hqC
    rw [←hI,←hJ] at hN
    apply Filter.mem_of_superset (inter_mem hBall hN)
    rintro u ⟨huB,hu | hu⟩
    · exact ⟨huB,i,hi,hu⟩
    · exact ⟨huB,j,hJmem,hu⟩
  let a := v i 0
  let b := v i 1
  let c := v i 2
  have hI : T i = convexHull ℝ ({a,b,c} : Set ℂ) := hT i
  have hI' : T i = convexHull ℝ ({b,c,a} : Set ℂ) := by rw [hI,origin_triangle_cyclic_set]
  have hI'' : T i = convexHull ℝ ({c,a,b} : Set ℂ) := by rw [hI',origin_triangle_cyclic_set]
  have hABC : 0 < orient a b c := hPos i
  have hBCA : 0 < orient b c a := (orient_cyclic a b c) ▸ hABC
  have hCAB : 0 < orient c a b := (orient_cyclic c a b).symm ▸ hABC
  have hAB := origin_triangle_on_positive_side a b c q hABC (hI ▸ hqi)
  have hBC := origin_triangle_on_positive_side b c a q hBCA (hI' ▸ hqi)
  have hCA := origin_triangle_on_positive_side c a b q hCAB (hI'' ▸ hqi)
  rcases hAB.eq_or_lt with h | hAB
  · exact hAcross a b c hI (hNorm i 0) (hNorm i 1) hABC h.symm
  rcases hBC.eq_or_lt with h | hBC
  · exact hAcross b c a hI' (hNorm i 1) (hNorm i 2) hBCA h.symm
  rcases hCA.eq_or_lt with h | hCA
  · exact hAcross c a b hI'' (hNorm i 2) (hNorm i 0) hCAB h.symm
  have hN := actual_ideal_triangle_mem_nhds_of_strict_sides a b c q hABC hAB hBC hCA
  rw [←hI] at hN
  exact Filter.mem_of_superset (inter_mem hBall hN) fun u hu => ⟨hu.1,i,hi,hu.2⟩

set_option maxHeartbeats 1700000 in
-- Disjoint open unions of reachable and remaining triangles contradict finite disk connectedness.
/-- A full physical ideal triangle cover with both sides paired has
connected dual incidence in the actual finite disk. -/
theorem actual_origin_paired_triangle_cover_dual_connected {ι : Type*}
    (T : ι → Set ℂ) (v : ι → Fin 3 → ℂ)
    (hT : ∀ i, T i = convexHull ℝ ({v i 0,v i 1,v i 2} : Set ℂ))
    (hNorm : ∀ i j, ‖v i j‖ = 1) (hPos : ∀ i, 0 < orient (v i 0) (v i 1) (v i 2))
    (hCover : ball (0 : ℂ) 1 ⊆ ⋃ i, T i)
    (hPair : ∀ i a b c, T i = convexHull ℝ ({a,b,c} : Set ℂ) →
      0 < orient a b c → ∃ j d, T j = convexHull ℝ ({b,a,d} : Set ℂ) ∧ 0 < orient b a d)
    (i j : ι) :
    Relation.ReflTransGen (fun k l => ((T k ∩ T l) ∩ ball (0 : ℂ) 1).Nonempty) i j := by
  classical
  let B := ball (0 : ℂ) 1
  let R (k l : ι) := ((T k ∩ T l) ∩ B).Nonempty
  let L := {k | Relation.ReflTransGen R i k}
  have hL (k : ι) (hk : k ∈ L) (l : ι) (hkl : R k l) : l ∈ L := hk.tail hkl
  have hR (k : ι) (hk : k ∈ Lᶜ) (l : ι) (hkl : R k l) : l ∈ Lᶜ := by
    intro hl
    obtain ⟨q,⟨hqk,hql⟩,hqB⟩ := hkl
    exact hk (hL l hl k ⟨q,⟨hql,hqk⟩,hqB⟩)
  let U := {q : ℂ | q ∈ B ∧ ∃ k ∈ L, q ∈ T k}
  let V := {q : ℂ | q ∈ B ∧ ∃ k ∈ Lᶜ, q ∈ T k}
  have hU : IsOpen U := actual_origin_incidence_closed_triangle_union_open T v hT hNorm hPos
    hPair L hL
  have hV : IsOpen V := actual_origin_incidence_closed_triangle_union_open T v hT hNorm hPos
    hPair Lᶜ hR
  have hDis : Disjoint U V := by
    apply Set.disjoint_left.mpr
    rintro q ⟨hq,k,hk,hqk⟩ ⟨_,l,hl,hql⟩
    exact hl (hL k hk l ⟨q,⟨hqk,hql⟩,hq⟩)
  have hUV : B ⊆ U ∪ V := by
    intro q hq
    obtain ⟨k,hqk⟩ := mem_iUnion.mp (hCover hq)
    by_cases hk : k ∈ L
    · exact Or.inl ⟨hq,k,hk,hqk⟩
    · exact Or.inr ⟨hq,k,hk,hqk⟩
  have hWitness (k : ι) : (B ∩ T k).Nonempty := by
    let a := v k 0
    let b := v k 1
    have hab : a ≠ b := by
      intro h
      have hp := hPos k
      change 0 < orient a b (v k 2) at hp
      rw [h,show orient b b (v k 2) = 0 by simp [orient]] at hp
      exact (lt_irrefl _ hp)
    have ha : a ∈ closedBall (0 : ℂ) 1 := by
      simpa only [mem_closedBall,dist_zero_right] using (hNorm k 0).le
    have hb : b ∈ closedBall (0 : ℂ) 1 := by
      simpa only [mem_closedBall,dist_zero_right] using (hNorm k 1).le
    let : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
    let m := midpoint ℝ a b
    have hm : m ∈ openSegment ℝ a b := midpoint_mem_openSegment a b
    have hmB : m ∈ B := by
      simpa only [interior_closedBall'] using
        (strictConvex_closedBall ℝ (0 : ℂ) 1).openSegment_subset ha hb hab hm
    exact ⟨m,hmB,(hT k).symm ▸ open_chord_mem_ideal_triangle a b (v k 2) m hm⟩
  obtain ⟨qi,hqi,hi⟩ := hWitness i
  have hBU : B ⊆ U := (convex_ball (0 : ℂ) 1).isPreconnected.subset_left_of_subset_union
    hU hV hDis hUV ⟨qi,hqi,hqi,i,Relation.ReflTransGen.refl,hi⟩
  obtain ⟨qj,hqj,hj⟩ := hWitness j
  obtain ⟨_,k,hk,hqk⟩ := hBU hqj
  exact hL k hk j ⟨qj,⟨hqk,hj⟩,hqj⟩

end WP.V5.Brownian.BC
