import Papers.WP.Proof.Topology.PlanarPolygonInternalDiagonal
import Vendor.PlanarJordan.Schoenflies.GeneralCrosscut

/-! Subdivision by actual internal diagonals and finite triangulation of closed polygonal regions. -/

/-! The original vertex list along an arc, closed by an internal
diagonal, is a smaller simple polygon before deletion of flat vertices. -/

noncomputable section
set_option autoImplicit false

open Function Set Schoenflies

namespace WP.Spectral.RelativeGeodesic

private theorem polygon_vertex_mem_edge_endpoints {m : ℕ} (P : ClosedPolygon m)
    (i j : ZMod (m + 3)) (h : P.vertex j ∈ P.edge i) :
    P.vertex j ∈ ({P.vertex i, P.vertex (i + 1)} : Set Plane) := by
  by_cases he : j = i
  · exact Or.inl (congrArg P.vertex he)
  exact P.edges_meet i j (fun e => he e.symm)
    ⟨h, ClosedPolygon.vertex_mem_edge (P := P) (i := j)⟩

/-- The forward arc of an original polygon and a clean internal
diagonal close up to an exact shorter cyclic vertex list. -/
theorem exists_prePolygon_of_original_arc_and_internal_diagonal
    {m r : ℕ} (P : ClosedPolygon m) (a : ZMod (m + 3))
    (hLength : r + 2 ≤ m + 2)
    (hDiag : openSegment ℝ (P.vertex a) (P.vertex (a + ((r + 2 : ℕ) : ZMod (m + 3)))) ⊆
      inside P.carrier) :
    ∃ Q : PrePolygon r, Q.carrier =
      P.arc a (r + 2) ∪ segment ℝ (P.vertex a) (P.vertex (a + ((r + 2 : ℕ) : ZMod (m + 3)))) := by
  let k := r + 2
  let b := a + (k : ZMod (m + 3))
  let shift (j : ZMod (r + 3)) : ZMod (m + 3) := a + (j.val : ZMod (m + 3))
  let w (j : ZMod (r + 3)) : Plane := P.vertex (shift j)
  let E (j : ZMod (r + 3)) := segment ℝ (w j) (w (j + 1))
  let D := segment ℝ (P.vertex a) (P.vertex b)
  have hBound (j : ZMod (r + 3)) : j.val ≤ k := by
    have := ZMod.val_lt j
    dsimp [k]
    omega
  have hOldBound (j : ZMod (r + 3)) : j.val < m + 3 := by
    have := hBound j
    dsimp [k] at this
    omega
  have hShift : Injective shift := by
    intro i j he
    apply ZMod.val_injective
    exact P.natCast_shift_inj a (hOldBound i) (hOldBound j) (congrArg P.vertex he)
  have hw : Injective w := P.vertex_inj.comp hShift
  have hEdge (j : ZMod (r + 3)) (hj : j.val < k) : E j = P.edge (shift j) := by
    have hJ : (j + 1).val = j.val + 1 := by
      have hCast : j + 1 = ((j.val + 1 : ℕ) : ZMod (r + 3)) := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
      rw [hCast, ZMod.val_natCast, Nat.mod_eq_of_lt]
      dsimp [k] at hj
      omega
    change segment ℝ (P.vertex (shift j)) (P.vertex (shift (j + 1))) = _
    rw [ClosedPolygon.edge, show shift (j + 1) = shift j + 1 by
      dsimp [shift]
      rw [hJ, Nat.cast_add, Nat.cast_one, add_assoc]]
  have hLast (j : ZMod (r + 3)) (hj : j.val = k) :
      w j = P.vertex b ∧ w (j + 1) = P.vertex a := by
    have hJ : j + 1 = 0 := by
      have he : j + 1 = ((j.val + 1 : ℕ) : ZMod (r + 3)) := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
      rw [he, hj, show k + 1 = r + 3 by rfl, ZMod.natCast_self]
    refine ⟨?_, by simp [w, shift, hJ]⟩
    change P.vertex (a + (j.val : ZMod (m + 3))) = P.vertex (a + (k : ZMod (m + 3)))
    rw [hj]
  have hLastEdge (j : ZMod (r + 3)) (hj : j.val = k) : E j = D := by
    change segment ℝ (w j) (w (j + 1)) = _
    rw [(hLast j hj).1, (hLast j hj).2, segment_symm]
  have hInteriorComplement : inside P.carrier ⊆ P.carrierᶜ :=
    (IsRegionOf.inside P.carrier).subset_compl
  have hDEnds {x : Plane} (hx : x ∈ D) (hC : x ∈ P.carrier) :
      x = P.vertex a ∨ x = P.vertex b := by
    change x ∈ segment ℝ (P.vertex a) (P.vertex b) at hx
    rw [segment_eq_image_lineMap] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    by_cases h0 : t = 0
    · left
      rw [h0, AffineMap.lineMap_apply_zero]
    by_cases h1 : t = 1
    · right
      rw [h1, AffineMap.lineMap_apply_one]
    have hIn : AffineMap.lineMap (P.vertex a) (P.vertex b) t ∈
        openSegment ℝ (P.vertex a) (P.vertex b) := by
      rw [openSegment_eq_image_lineMap]
      exact ⟨t, ⟨lt_of_le_of_ne ht.1 (fun he => h0 he.symm), lt_of_le_of_ne ht.2 h1⟩, rfl⟩
    exact False.elim (hInteriorComplement (hDiag hIn) hC)
  have hMeet (i j : ZMod (r + 3)) (hne : i ≠ j) :
      E i ∩ E j ⊆ {w i, w (i + 1)} := by
    rintro x ⟨hi, hj⟩
    obtain hiL | hiL := (hBound i).lt_or_eq
    · have hiE : x ∈ P.edge (shift i) := hEdge i hiL ▸ hi
      have hs : w (i + 1) = P.vertex (shift i + 1) := by
        have hI : (i + 1).val = i.val + 1 := by
          have hCast : i + 1 = ((i.val + 1 : ℕ) : ZMod (r + 3)) := by
            rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
          rw [hCast, ZMod.val_natCast, Nat.mod_eq_of_lt]
          dsimp [k] at hiL
          omega
        change P.vertex (shift (i + 1)) = _
        dsimp [shift]
        rw [hI, Nat.cast_add, Nat.cast_one, add_assoc]
      obtain hjL | hjL := (hBound j).lt_or_eq
      · rw [hs]
        have hjE : x ∈ P.edge (shift j) := hEdge j hjL ▸ hj
        exact P.edges_meet _ _ (fun h => hne (hShift h)) ⟨hiE, hjE⟩
      · have hE : x ∈ D := hLastEdge j hjL ▸ hj
        have hC : x ∈ P.carrier := mem_iUnion.mpr ⟨shift i, hiE⟩
        rw [hs]
        rcases hDEnds hE hC with he | he
        · exact he.symm ▸ polygon_vertex_mem_edge_endpoints P (shift i) a (he ▸ hiE)
        · exact he.symm ▸ polygon_vertex_mem_edge_endpoints P (shift i) b (he ▸ hiE)
    · obtain hjL | hjL := (hBound j).lt_or_eq
      · have hjE : x ∈ P.edge (shift j) := hEdge j hjL ▸ hj
        have hC : x ∈ P.carrier := mem_iUnion.mpr ⟨shift j, hjE⟩
        rw [(hLast i hiL).1, (hLast i hiL).2]
        exact (hDEnds (hLastEdge i hiL ▸ hi) hC).symm
      · exact False.elim (hne (ZMod.val_injective _ (hiL.trans hjL.symm)))
  let Q : PrePolygon r := ⟨w, hw, hMeet⟩
  refine ⟨Q, ?_⟩
  change (⋃ j, E j) = P.arc a k ∪ D
  ext x
  constructor
  · intro hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    obtain h | h := (hBound j).lt_or_eq
    · exact Or.inl (ClosedPolygon.mem_arc_iff.mpr ⟨j.val, h, hEdge j h ▸ hj⟩)
    · exact Or.inr (hLastEdge j h ▸ hj)
  · rintro (hx | hx)
    · obtain ⟨j, hj, he⟩ := ClosedPolygon.mem_arc_iff.mp hx
      let u : ZMod (r + 3) := j
      have hu : u.val = j := by exact ZMod.val_natCast_of_lt (by dsimp [k] at hj; omega)
      have huv : u.val < k := hu.symm ▸ hj
      have huE : x ∈ P.edge (shift u) := by simpa only [shift, hu] using he
      exact mem_iUnion.mpr ⟨u, (hEdge u huv).symm ▸ huE⟩
    · let u : ZMod (r + 3) := k
      have hu : u.val = k := ZMod.val_natCast_of_lt (by dsimp [k]; omega)
      exact mem_iUnion.mpr ⟨u, (hLastEdge u hu).symm ▸ hx⟩

end WP.Spectral.RelativeGeodesic

end

/-! The original internal diagonal splits the actual Jordan carrier
into two polygons with fewer corners and disjoint interiors. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Function Set Schoenflies

namespace WP.Spectral.RelativeGeodesic

/-- The existing deletion of redundant vertices, with its numerical
bound retained for strong induction on the number of vertices. The
rotation and deletion steps are those of the vendored realization. -/
theorem exists_count_bounded_closedPolygon_of_prePolygon :
    ∀ (m : ℕ) (P : PrePolygon m), ∃ (n : ℕ) (Q : ClosedPolygon n), n ≤ m ∧ Q.carrier = P.carrier := by
  intro m
  induction m with
  | zero =>
    intro P
    by_cases h : ∀ i : ZMod (0 + 3),
        Plane.det (P.vertex (i - 1) - P.vertex i) (P.vertex (i + 1) - P.vertex i) ≠ 0
    · exact ⟨0, ⟨P.vertex, P.vertex_inj, P.edges_meet, h⟩, le_rfl, rfl⟩
    · push Not at h
      obtain ⟨i, hi⟩ := h
      apply False.elim
      apply PrePolygon.not_collinear_triangle (P.rotate (i + 1))
      have h0 : i + 1 + (-1 : ZMod (0 + 3)) = i := by ring
      have h1 : i + 1 + (-1 - 1 : ZMod (0 + 3)) = i - 1 := by ring
      simp only [PrePolygon.rotate_vertex, h0, h1, add_zero]
      exact P.mem_openSegment_of_det_eq_zero i hi
  | succ m ih =>
    intro P
    by_cases h : ∀ i : ZMod (m + 1 + 3),
        Plane.det (P.vertex (i - 1) - P.vertex i) (P.vertex (i + 1) - P.vertex i) ≠ 0
    · exact ⟨m + 1, ⟨P.vertex, P.vertex_inj, P.edges_meet, h⟩, le_rfl, rfl⟩
    · push Not at h
      obtain ⟨i, hi⟩ := h
      have hColl : (P.rotate (i + 1)).vertex (-1) ∈
          openSegment ℝ ((P.rotate (i + 1)).vertex (-1 - 1)) ((P.rotate (i + 1)).vertex 0) := by
        have h0 : i + 1 + (-1 : ZMod (m + 1 + 3)) = i := by ring
        have h1 : i + 1 + (-1 - 1 : ZMod (m + 1 + 3)) = i - 1 := by ring
        simp only [PrePolygon.rotate_vertex, h0, h1, add_zero]
        exact P.mem_openSegment_of_det_eq_zero i hi
      obtain ⟨n, Q, hn, hQ⟩ := ih (PrePolygon.deleteLast (P.rotate (i + 1)) hColl)
      exact ⟨n, Q, hn.trans (Nat.le_succ _), by rw [hQ, PrePolygon.carrier_deleteLast, PrePolygon.carrier_rotate]⟩

private theorem diagonal_endpoint_deletion_subset_openSegment {p q : Plane} :
    segment ℝ p q \ {p, q} ⊆ openSegment ℝ p q := by
  rintro x ⟨hx, hNo⟩
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  have h0 : t ≠ 0 := fun h => hNo (by rw [h, AffineMap.lineMap_apply_zero]; exact Or.inl rfl)
  have h1 : t ≠ 1 := fun h => hNo (by rw [h, AffineMap.lineMap_apply_one]; exact Or.inr rfl)
  rw [openSegment_eq_image_lineMap]
  exact ⟨t, ⟨lt_of_le_of_ne ht.1 (fun he => h0 he.symm), lt_of_le_of_ne ht.2 h1⟩, rfl⟩

/-- An actual straight internal diagonal splits the given simple polygon
into two strictly smaller simple polygon carriers. The closed regions
cover the original closed region and the two open interiors are disjoint. -/
theorem exists_split_closedPolygon_into_smaller_polygons
    {m : ℕ} (P : ClosedPolygon m) (a : ZMod (m + 3)) {k : ℕ}
    (hMin : 2 ≤ k) (hMax : k ≤ m + 1)
    (hDiag : openSegment ℝ (P.vertex a) (P.vertex (a + (k : ZMod (m + 3)))) ⊆ inside P.carrier) :
    ∃ (m₁ m₂ : ℕ) (Q₁ : ClosedPolygon m₁) (Q₂ : ClosedPolygon m₂),
      m₁ < m ∧ m₂ < m ∧ m₁ + m₂ < m ∧
      let b := a + (k : ZMod (m + 3))
      let D := segment ℝ (P.vertex a) (P.vertex b)
      Q₁.carrier = P.arc a k ∪ D ∧ Q₂.carrier = P.arc b (m + 3 - k) ∪ D ∧
      inside P.carrier \ D = inside Q₁.carrier ∪ inside Q₂.carrier ∧
      Disjoint (inside Q₁.carrier) (inside Q₂.carrier) ∧
      closure (inside P.carrier) = closure (inside Q₁.carrier) ∪ closure (inside Q₂.carrier) := by
  let b := a + (k : ZMod (m + 3))
  let D := segment ℝ (P.vertex a) (P.vertex b)
  let A := P.arc a k
  let B := P.arc b (m + 3 - k)
  have hK : k ≤ m + 3 := by omega
  have hBack : b + ((m + 3 - k : ℕ) : ZMod (m + 3)) = a := by
    dsimp [b]
    rw [add_assoc, ← Nat.cast_add, Nat.add_sub_cancel' hK, ZMod.natCast_self, add_zero]
  have hN : P.vertex a ≠ P.vertex b := by
    intro he
    have hIndex : a = b := P.vertex_inj he
    have hZero : (k : ZMod (m + 3)) = 0 := by
      apply add_left_cancel (a := a)
      rw [add_zero]
      exact hIndex.symm
    have hVal := congrArg ZMod.val hZero
    rw [ZMod.val_natCast_of_lt (show k < m + 3 by omega), ZMod.val_zero] at hVal
    omega
  have hA : IsArcBetween A (P.vertex a) (P.vertex b) :=
    P.isArcBetween_arc a (by omega) (by omega)
  have hB : IsArcBetween B (P.vertex a) (P.vertex b) := by
    have h := P.isArcBetween_arc b (k := m + 3 - k) (by omega) (by omega)
    rw [hBack] at h
    exact h.reverse
  have hCut : IsCutPair P.carrier (P.vertex a) (P.vertex b) A B :=
    ⟨hA, hB, P.arc_union a hK, P.arc_inter a (by omega) (by omega)⟩
  have hCross : IsCrosscut P.carrier D (P.vertex a) (P.vertex b) :=
    ⟨P.isJordanCurve_carrier, isArcBetween_segment hN, isPolygonal_segment _ _,
      P.vertex_mem_carrier, P.vertex_mem_carrier, diagonal_endpoint_deletion_subset_openSegment.trans hDiag⟩
  have hCrossCollars : HasArcCollars (inside P.carrier) D :=
    hasArcCollars_segment hN (jordan_curve_theorem hCross.curve).isOpen_inside
      hCross.left_notMem_inside hCross.right_notMem_inside hCross.sdiff_subset
  let hj (S : Set Plane) (h : IsJordanCurve S) : IsSeparating S := jordan_curve_theorem h
  have hSplit := hCross.inside_diff_eq hj hCut hCrossCollars
  have hDisjoint := hCross.disjoint_sides hj hCut
  let r := k - 2
  let s := m + 3 - k - 2
  have hr : r + 2 = k := by dsimp [r]; omega
  have hs : s + 2 = m + 3 - k := by dsimp [s]; omega
  have hDiag₁ : openSegment ℝ (P.vertex a) (P.vertex (a + ((r + 2 : ℕ) : ZMod (m + 3)))) ⊆
      inside P.carrier := by rwa [hr]
  have hDiag₂ : openSegment ℝ (P.vertex b) (P.vertex (b + ((s + 2 : ℕ) : ZMod (m + 3)))) ⊆
      inside P.carrier := by rwa [hs, hBack, openSegment_symm]
  obtain ⟨J₁, hJ₁⟩ := exists_prePolygon_of_original_arc_and_internal_diagonal P a (by omega) hDiag₁
  obtain ⟨J₂, hJ₂⟩ := exists_prePolygon_of_original_arc_and_internal_diagonal P b (by omega) hDiag₂
  obtain ⟨m₁, Q₁, hm₁, hQ₁⟩ := exists_count_bounded_closedPolygon_of_prePolygon r J₁
  obtain ⟨m₂, Q₂, hm₂, hQ₂⟩ := exists_count_bounded_closedPolygon_of_prePolygon s J₂
  have hQ₁' : Q₁.carrier = A ∪ D := by
    rw [hQ₁, hJ₁, hr]
  have hQ₂' : Q₂.carrier = B ∪ D := by
    rw [hQ₂, hJ₂, hs, hBack, segment_symm]
  refine ⟨m₁, m₂, Q₁, Q₂, by omega, by omega, by omega, hQ₁', hQ₂', ?_, ?_, ?_⟩
  · rwa [hQ₁', hQ₂']
  · rwa [hQ₁', hQ₂']
  have hDC : D ⊆ inside P.carrier ∪ P.carrier := by
    intro x hx
    by_cases hC : x ∈ ({P.vertex a, P.vertex b} : Set Plane)
    · exact Or.inr (hC.elim (fun he => he.symm ▸ hCross.left_mem) (fun he => he.symm ▸ hCross.right_mem))
    · exact Or.inl (hCross.sdiff_subset ⟨hx, hC⟩)
  have hCloseOld := (IsRegionOf.inside P.carrier).closure_eq (jordan_curve_theorem P.isJordanCurve_carrier)
  rw [hQ₁', hQ₂', hCloseOld, hCross.closure_side hj hCut, hCross.closure_side hj hCut.symm]
  have hCarrier : inside P.carrier ∪ P.carrier = inside P.carrier ∪ (A ∪ B) :=
    congrArg (inside P.carrier ∪ ·) hCut.union_eq.symm
  rw [hCarrier]
  ext x
  change (x ∈ inside P.carrier ∨ x ∈ A ∨ x ∈ B) ↔
    (x ∈ inside (A ∪ D) ∨ x ∈ A ∨ x ∈ D) ∨ (x ∈ inside (B ∪ D) ∨ x ∈ B ∨ x ∈ D)
  constructor
  · rintro (hInside | hA | hB)
    · by_cases hD : x ∈ D
      · exact Or.inl (Or.inr (Or.inr hD))
      · have hx : x ∈ inside P.carrier \ D := ⟨hInside, hD⟩
        have hSides : x ∈ inside (A ∪ D) ∪ inside (B ∪ D) := hSplit ▸ hx
        exact hSides.elim (fun h => Or.inl (Or.inl h)) (fun h => Or.inr (Or.inl h))
    · exact Or.inl (Or.inr (Or.inl hA))
    · exact Or.inr (Or.inr (Or.inl hB))
  · have hD' : x ∈ D → x ∈ inside P.carrier ∨ x ∈ A ∨ x ∈ B := by
      intro h
      have hMem := hDC h
      apply hMem.imp_right
      intro hC
      change x ∈ A ∪ B
      rw [hCut.union_eq]
      exact hC
    rintro ((h | h | h) | (h | h | h))
    · exact Or.inl (hCross.side_subset hj hCut h).1
    · exact Or.inr (Or.inl h)
    · exact hD' h
    · exact Or.inl (hCross.side_subset hj hCut.symm h).1
    · exact Or.inr (Or.inr h)
    · exact hD' h

end WP.Spectral.RelativeGeodesic

end

/-! Finite triangular decomposition on the original simple polygon.
The open triangle interiors are mutually disjoint and their closures
cover exactly the original closed region. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Set Schoenflies

namespace WP.Spectral.RelativeGeodesic

private theorem exists_internal_diagonal_with_proper_arc_lengths
    {m : ℕ} (P : ClosedPolygon m) (hm : 0 < m) :
    ∃ (i : ZMod (m + 3)) (k : ℕ), 2 ≤ k ∧ k ≤ m + 1 ∧
      openSegment ℝ (P.vertex i) (P.vertex (i + (k : ZMod (m + 3)))) ⊆ inside P.carrier := by
  obtain ⟨i, j, hNe, hPred, hSucc, hD⟩ := exists_closed_polygon_internal_diagonal hm P
  let k := (j - i).val
  have hCast : (k : ZMod (m + 3)) = j - i := ZMod.natCast_zmod_val _
  have hNext : i + (k : ZMod (m + 3)) = j := by rw [hCast]; abel
  have hKLow : 2 ≤ k := by
    by_contra! h
    have hSmall : k = 0 ∨ k = 1 := by omega
    rcases hSmall with hZero | hOne
    · apply hNe
      simpa only [hZero, Nat.cast_zero, add_zero] using hNext.symm
    · apply hSucc
      simpa only [hOne, Nat.cast_one] using hNext.symm
  have hKHigh : k ≤ m + 1 := by
    by_contra! h
    have hMax : k = m + 2 := by
      have hlt := ZMod.val_lt (j - i)
      change k < m + 3 at hlt
      omega
    have hN : (k : ZMod (m + 3)) + 1 = 0 := by
      rw [← Nat.cast_one, ← Nat.cast_add, hMax, show m + 2 + 1 = m + 3 by rfl, ZMod.natCast_self]
    have hNeg : (k : ZMod (m + 3)) = -1 := eq_neg_iff_add_eq_zero.mpr hN
    apply hPred
    simpa only [hNeg, sub_eq_add_neg] using hNext.symm
  exact ⟨i, k, hKLow, hKHigh, hNext.symm ▸ hD⟩

/-- Triangulate the given polygon's actual closed carrier. The list
has at most the usual vertex-count bound, and every triangle's
interior is in the original bounded Jordan component. -/
theorem exists_finite_triangular_decomposition_of_closedPolygon :
    ∀ (m : ℕ) (P : ClosedPolygon m), ∃ T : List (ClosedPolygon 0),
      T.length ≤ m + 1 ∧
      T.Pairwise (fun Q R => Disjoint (inside Q.carrier) (inside R.carrier)) ∧
      (∀ Q ∈ T, inside Q.carrier ⊆ inside P.carrier) ∧
      ∀ p : Plane, p ∈ closure (inside P.carrier) ↔ ∃ Q ∈ T, p ∈ closure (inside Q.carrier) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro P
    by_cases hZero : m = 0
    · subst m
      refine ⟨[P], by simp, by simp, ?_, ?_⟩
      · intro Q hQ
        have h : Q = P := by simpa only [List.mem_singleton] using hQ
        exact h ▸ Subset.rfl
      · intro p
        simp
    have hm : 0 < m := Nat.pos_of_ne_zero hZero
    obtain ⟨a, k, hLow, hHigh, hDiag⟩ := exists_internal_diagonal_with_proper_arc_lengths P hm
    obtain ⟨m₁, m₂, Q₁, Q₂, hLess₁, hLess₂, hTotal, _, _, hSplit, hDisjoint, hCover⟩ :=
      exists_split_closedPolygon_into_smaller_polygons P a hLow hHigh hDiag
    obtain ⟨T₁, hLen₁, hP₁, hSub₁, hC₁⟩ := ih m₁ hLess₁ Q₁
    obtain ⟨T₂, hLen₂, hP₂, hSub₂, hC₂⟩ := ih m₂ hLess₂ Q₂
    have hParent₁ : inside Q₁.carrier ⊆ inside P.carrier := by
      intro x hx
      have h := hSplit.symm ▸ (show x ∈ inside Q₁.carrier ∪ inside Q₂.carrier from Or.inl hx)
      exact h.1
    have hParent₂ : inside Q₂.carrier ⊆ inside P.carrier := by
      intro x hx
      have h := hSplit.symm ▸ (show x ∈ inside Q₁.carrier ∪ inside Q₂.carrier from Or.inr hx)
      exact h.1
    refine ⟨T₁ ++ T₂, ?_, ?_, ?_, ?_⟩
    · rw [List.length_append]
      omega
    · exact List.pairwise_append.mpr ⟨hP₁, hP₂,
        fun _ hQ _ hR => hDisjoint.mono (hSub₁ _ hQ) (hSub₂ _ hR)⟩
    · intro Q hQ
      rcases List.mem_append.mp hQ with hQ | hQ
      · exact (hSub₁ Q hQ).trans hParent₁
      · exact (hSub₂ Q hQ).trans hParent₂
    · intro p
      rw [hCover]
      constructor
      · rintro (h | h)
        · obtain ⟨Q, hQ, hIn⟩ := (hC₁ p).mp h
          exact ⟨Q, List.mem_append.mpr (Or.inl hQ), hIn⟩
        · obtain ⟨Q, hQ, hIn⟩ := (hC₂ p).mp h
          exact ⟨Q, List.mem_append.mpr (Or.inr hQ), hIn⟩
      · rintro ⟨Q, hQ, hIn⟩
        rcases List.mem_append.mp hQ with hQ | hQ
        · exact Or.inl ((hC₁ p).mpr ⟨Q, hQ, hIn⟩)
        · exact Or.inr ((hC₂ p).mpr ⟨Q, hQ, hIn⟩)

end WP.Spectral.RelativeGeodesic

end
