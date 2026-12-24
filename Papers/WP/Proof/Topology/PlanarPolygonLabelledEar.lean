import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Papers.WP.Proof.Topology.PlanarPolygonTriangulation
import Vendor.PlanarJordan.Schoenflies.GeneralCrosscut
import Vendor.PlanarJordan.Schoenflies.PolygonalJordan

/-! Finite reductions by labelled ears preserving a specified original polygon edge. -/

section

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
theorem exists_labelled_prePolygon_of_original_arc_and_internal_diagonal
    {m r : ℕ} (P : ClosedPolygon m) (a : ZMod (m + 3))
    (hLength : r + 2 ≤ m + 2)
    (hDiag : openSegment ℝ (P.vertex a) (P.vertex (a + ((r + 2 : ℕ) : ZMod (m + 3)))) ⊆
      inside P.carrier) :
    ∃ Q : PrePolygon r,
      (∀ j : ZMod (r + 3), Q.vertex j = P.vertex (a + (j.val : ZMod (m + 3)))) ∧
      Q.carrier = P.arc a (r + 2) ∪
        segment ℝ (P.vertex a) (P.vertex (a + ((r + 2 : ℕ) : ZMod (m + 3)))) := by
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
  refine ⟨Q, fun _ => rfl, ?_⟩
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



/-- A simple polygon's vertex set has no collinear triple of distinct vertices. -/
def ClosedPolygon.AllTriplesNoncollinear {m : ℕ} (P : ClosedPolygon m) : Prop :=
  ∀ i j k : ZMod (m + 3), i ≠ j → j ≠ k → i ≠ k →
    Plane.det (P.vertex i - P.vertex j) (P.vertex k - P.vertex j) ≠ 0

private theorem cyclic_corner_indices_distinct (n : ℕ) (i : ZMod (n + 3)) :
    i - 1 ≠ i ∧ i ≠ i + 1 ∧ i - 1 ≠ i + 1 := by
  have h₁ : (1 : ZMod (n + 3)) ≠ 0 := ClosedPolygon.one_ne_zero' (m := n)
  have h₂ : (2 : ZMod (n + 3)) ≠ 0 := by
    intro h
    have hVal := congrArg ZMod.val h
    rw [show (2 : ZMod (n + 3)) = ((2 : ℕ) : ZMod (n + 3)) from rfl,
      ZMod.val_natCast_of_lt (by omega : 2 < n + 3), ZMod.val_zero] at hVal
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro h
    exact h₁ (by linear_combination -h)
  · intro h
    exact h₁ (by linear_combination -h)
  · intro h
    exact h₂ (by linear_combination -h)

/-- In an original arc with no collinear triple, closing it by a clean
internal diagonal preserves every literal original vertex. -/
theorem exists_labelled_closedPolygon_of_original_arc_and_internal_diagonal
    {m r : ℕ} (P : ClosedPolygon m) (hGP : ClosedPolygon.AllTriplesNoncollinear P)
    (a : ZMod (m + 3)) (hLength : r + 2 ≤ m + 2)
    (hDiag : openSegment ℝ (P.vertex a) (P.vertex (a + ((r + 2 : ℕ) : ZMod (m + 3)))) ⊆
      inside P.carrier) :
    ∃ Q : ClosedPolygon r, ClosedPolygon.AllTriplesNoncollinear Q ∧
      (∀ j : ZMod (r + 3), Q.vertex j = P.vertex (a + (j.val : ZMod (m + 3)))) ∧
      Q.carrier = P.arc a (r + 2) ∪
        segment ℝ (P.vertex a) (P.vertex (a + ((r + 2 : ℕ) : ZMod (m + 3)))) := by
  obtain ⟨Q,hQ,hCarrier⟩ := exists_labelled_prePolygon_of_original_arc_and_internal_diagonal P a hLength hDiag
  let shift (j : ZMod (r + 3)) := a + (j.val : ZMod (m + 3))
  have hShift : Injective shift := by
    intro i j he
    apply Q.vertex_inj
    rw [hQ i, hQ j]
    exact congrArg P.vertex he
  have hTriple (i j k : ZMod (r + 3)) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
      Plane.det (Q.vertex i - Q.vertex j) (Q.vertex k - Q.vertex j) ≠ 0 := by
    rw [hQ i, hQ j, hQ k]
    exact hGP (shift i) (shift j) (shift k)
      (fun h => hij (hShift h)) (fun h => hjk (hShift h)) (fun h => hik (hShift h))
  have hCorner (i : ZMod (r + 3)) :
      Plane.det (Q.vertex (i - 1) - Q.vertex i) (Q.vertex (i + 1) - Q.vertex i) ≠ 0 := by
    obtain ⟨hij,hjk,hik⟩ := cyclic_corner_indices_distinct r i
    exact hTriple (i - 1) i (i + 1) hij hjk hik
  let R : ClosedPolygon r := ⟨Q.vertex,Q.vertex_inj,Q.edges_meet,hCorner⟩
  exact ⟨R,hTriple,hQ,hCarrier⟩


end WP.Spectral.RelativeGeodesic

end

section

/-! Both prescribed original cyclic vertex arcs are kept through a
diagonal subdivision when the original vertices are in general position. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Set Schoenflies

namespace WP.Spectral.RelativeGeodesic

/-- Subdivision with the exact cyclic index maps, and the same two
original bounded components obtained by the certified Jordan crosscut. -/
theorem exists_labelled_polygon_children
    {j k : ℕ} (P : ClosedPolygon (j + k + 1))
    (hGP : ClosedPolygon.AllTriplesNoncollinear P)
    (a : ZMod ((j + k + 1) + 3))
    (hDiag : openSegment ℝ (P.vertex a)
      (P.vertex (a + ((j + 2 : ℕ) : ZMod ((j + k + 1) + 3)))) ⊆ inside P.carrier) :
    let b := a + ((j + 2 : ℕ) : ZMod ((j + k + 1) + 3))
    let D := segment ℝ (P.vertex a) (P.vertex b)
    ∃ (L : ClosedPolygon j) (R : ClosedPolygon k),
      ClosedPolygon.AllTriplesNoncollinear L ∧ ClosedPolygon.AllTriplesNoncollinear R ∧
      (∀ i : ZMod (j + 3), L.vertex i = P.vertex (a + (i.val : ZMod ((j + k + 1) + 3)))) ∧
      (∀ i : ZMod (k + 3), R.vertex i = P.vertex (b + (i.val : ZMod ((j + k + 1) + 3)))) ∧
      L.carrier = P.arc a (j + 2) ∪ D ∧ R.carrier = P.arc b (k + 2) ∪ D ∧
      inside P.carrier \ D = inside L.carrier ∪ inside R.carrier ∧
      Disjoint (inside L.carrier) (inside R.carrier) ∧
      closure (inside P.carrier) = closure (inside L.carrier) ∪ closure (inside R.carrier) := by
  let b := a + ((j + 2 : ℕ) : ZMod ((j + k + 1) + 3))
  have hb : b + ((k + 2 : ℕ) : ZMod ((j + k + 1) + 3)) = a := by
    let N := (j + k + 1) + 3
    have hLength : (j + 2) + (k + 2) = N := by dsimp [N]; omega
    have hCast := congrArg (fun z : ℕ => (z : ZMod N)) hLength
    have hZero : ((j + 2 : ℕ) : ZMod N) + ((k + 2 : ℕ) : ZMod N) = 0 := by
      rw [← Nat.cast_add, hCast, ZMod.natCast_self]
    change a + ((j + 2 : ℕ) : ZMod N) + ((k + 2 : ℕ) : ZMod N) = a
    calc
      _ = a + (((j + 2 : ℕ) : ZMod N) + ((k + 2 : ℕ) : ZMod N)) := add_assoc _ _ _
      _ = a + 0 := congrArg (fun z : ZMod N => a + z) hZero
      _ = a := add_zero a
  have hDiag' : openSegment ℝ (P.vertex b)
      (P.vertex (b + ((k + 2 : ℕ) : ZMod ((j + k + 1) + 3)))) ⊆ inside P.carrier := by
    rw [hb, openSegment_symm]
    exact hDiag
  obtain ⟨L,hGP₁,hV₁,hC₁⟩ :=
    exists_labelled_closedPolygon_of_original_arc_and_internal_diagonal P hGP a
      (r := j) (by omega) hDiag
  obtain ⟨R,hGP₂,hV₂,hC₂⟩ :=
    exists_labelled_closedPolygon_of_original_arc_and_internal_diagonal P hGP b
      (r := k) (by omega) hDiag'
  rw [hb, segment_symm] at hC₂
  obtain ⟨_,_,Q₁,Q₂,_,_,_,hQ₁,hQ₂,hSplit,hDisj,hCover⟩ :=
    exists_split_closedPolygon_into_smaller_polygons P a (k := j + 2) (by omega) (by omega) hDiag
  have hLen : (j + k + 1) + 3 - (j + 2) = k + 2 := by omega
  rw [hLen] at hQ₂
  have hC₁' : Q₁.carrier = L.carrier := hQ₁.trans hC₁.symm
  have hC₂' : Q₂.carrier = R.carrier := hQ₂.trans hC₂.symm
  rw [hC₁', hC₂'] at hSplit hDisj hCover
  exact ⟨L,R,hGP₁,hGP₂,hV₁,hV₂,hC₁,hC₂,hSplit,hDisj,hCover⟩


end WP.Spectral.RelativeGeodesic

end

section

/-! Exact cyclic edge indices for a diagonal subdivision and for a
child ear away from its closing diagonal. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Set Schoenflies

namespace WP.Spectral.RelativeGeodesic

/-- The two arcs of a diagonal splitting have disjoint sets of original
edge indices. -/
theorem polygon_diagonal_forward_edge_indices_disjoint
    (m k : ℕ) (a : ZMod (m+3)) (hk : k ≤ m+3) :
    Disjoint {i : ZMod (m+3) | ∃ j < k, i = a + (j : ZMod (m+3))}
      {i : ZMod (m+3) | ∃ j < m+3-k, i = a + (k : ZMod (m+3)) + (j : ZMod (m+3))} := by
  rw [Set.disjoint_left]
  rintro i ⟨j,hj,hJ⟩ ⟨l,hl,hL⟩
  have h : (j : ZMod (m+3)) = ((k+l : ℕ) : ZMod (m+3)) := by
    apply add_left_cancel (a := a)
    calc
      _ = i := hJ.symm
      _ = _ := by simpa only [Nat.cast_add,add_assoc] using hL
  have hJ' : j < m+3 := hj.trans_le hk
  have hL' : k+l < m+3 := by omega
  have he := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt hJ', ZMod.val_natCast_of_lt hL'] at he
  omega

/-- Every original cyclic edge belongs to one forward arc of the split. -/
theorem polygon_diagonal_forward_edge_cover
    (m k : ℕ) (a i : ZMod (m+3)) (hk : k ≤ m+3) :
    (∃ j < k, i = a + (j : ZMod (m+3))) ∨
      ∃ j < m+3-k, i = a + (k : ZMod (m+3)) + (j : ZMod (m+3)) := by
  let j := (i-a).val
  have hJ : (j : ZMod (m+3)) = i-a := ZMod.natCast_zmod_val _
  have hJ' : j < m+3 := ZMod.val_lt _
  by_cases hj : j < k
  · exact Or.inl ⟨j,hj,by rw [hJ]; abel⟩
  have hkJ : k ≤ j := le_of_not_gt hj
  refine Or.inr ⟨j-k,by omega,?_⟩
  have he : (k+(j-k) : ℕ) = j := by omega
  have he' := congrArg (fun l : ℕ => (l : ZMod (m+3))) he
  calc
    _ = a + (j : ZMod (m+3)) := by rw[hJ]; abel
    _ = a + ((k+(j-k) : ℕ) : ZMod (m+3)) := congrArg (a + ·) he'.symm
    _ = _ := by simp only [Nat.cast_add,add_assoc]

/-- The closing edge index succeeds to the first vertex. -/
theorem polygon_closing_index_succ (r : ℕ) :
    ((r+2 : ℕ) : ZMod (r+3)) + 1 = 0 := by
  calc
    _ = ((r+2+1 : ℕ) : ZMod (r+3)) := by
      simpa only [Nat.cast_one] using (Nat.cast_add (R := ZMod (r+3)) (r+2) 1).symm
    _ = 0 := ZMod.natCast_self _

/-- The old index map is locally consecutive at a child tip whose two
incident edges avoid the closing diagonal. -/
theorem polygon_child_nondegenerate_tip_indices
    (m r : ℕ) (a : ZMod (m+3)) (i : ZMod (r+3))
    (hi : i ≠ ((r+2 : ℕ) : ZMod (r+3))) (hi' : i-1 ≠ ((r+2 : ℕ) : ZMod (r+3))) :
    let shift (j : ZMod (r+3)) := a + (j.val : ZMod (m+3))
    1 ≤ i.val ∧ i.val ≤ r+1 ∧ (i-1).val < r+2 ∧
      shift (i-1) = shift i-1 ∧ shift (i+1) = shift i+1 := by
  let L : ZMod (r+3) := (r+2 : ℕ)
  have hL : L+1 = 0 := polygon_closing_index_succ r
  have hVal : (i.val : ZMod (r+3)) = i := ZMod.natCast_zmod_val i
  have hI : i.val < r+3 := ZMod.val_lt i
  have hN : i.val ≠ r+2 := fun h => hi (by simpa only [h] using hVal.symm)
  have hLo : 1 ≤ i.val := by
    by_contra! h
    have hZ : i.val = 0 := by omega
    have hI₀ : i = 0 := by simpa only [hZ,Nat.cast_zero] using hVal.symm
    have hL₀ : L = -1 := eq_neg_iff_add_eq_zero.mpr hL
    apply hi'
    rw [hI₀,zero_sub]
    exact hL₀.symm
  have hHi : i.val ≤ r+1 := by omega
  have hRaw (v : ℕ) (hv : v < r+3) : ((v : ZMod (r+3)).val) = v :=
    ZMod.val_natCast_of_lt hv
  have hNsub : i.val - 1 + 1 = i.val := Nat.sub_add_cancel hLo
  have hPrev : ((i.val-1 : ℕ) : ZMod (r+3)) = i-1 := by
    apply add_right_cancel (b := 1)
    calc
      _ = ((i.val-1+1 : ℕ) : ZMod (r+3)) := by rw [Nat.cast_add,Nat.cast_one]
      _ = i := by rw [hNsub,hVal]
      _ = i-1+1 := (sub_add_cancel _ _).symm
  have hNext : ((i.val+1 : ℕ) : ZMod (r+3)) = i+1 := by rw [Nat.cast_add, Nat.cast_one, hVal]
  have hp : (i-1).val = i.val-1 := by rw [←hPrev,hRaw _ (by omega)]
  have hs : (i+1).val = i.val+1 := by rw [←hNext,hRaw _ (by omega)]
  refine ⟨hLo,hHi,by omega,?_,?_⟩
  · dsimp only
    rw [hp,Nat.cast_sub hLo,Nat.cast_one]
    abel
  · dsimp only
    rw [hs,Nat.cast_add,Nat.cast_one]
    abel

/-- The last edge of either labelled child is exactly its closing
diagonal in the original plane. -/
theorem labelled_child_closing_edge
    {m r : ℕ} (P : ClosedPolygon m) (Q : ClosedPolygon r) (a : ZMod (m+3))
    (hLabels : ∀ i : ZMod (r+3), Q.vertex i = P.vertex (a + (i.val : ZMod (m+3)))) :
    Q.edge ((r+2 : ℕ) : ZMod (r+3)) =
      segment ℝ (P.vertex (a + ((r+2 : ℕ) : ZMod (m+3)))) (P.vertex a) := by
  rw [ClosedPolygon.edge,polygon_closing_index_succ,hLabels,hLabels,
    ZMod.val_natCast_of_lt (by omega : r+2 < r+3),ZMod.val_zero,Nat.cast_zero,add_zero]


end WP.Spectral.RelativeGeodesic

end

section

/-! A general-position simple polygon has a labelled triangular ear
whose two boundary sides avoid a specified original edge. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

open Set Schoenflies

namespace WP.Spectral.RelativeGeodesic

/-- A labelled ear with the original vertices and Jordan side. The
third edge of a terminal triangle can be the designated old edge. -/
def HasLabelledEarAwayFrom {m : ℕ} (P : ClosedPolygon m) (base : ZMod (m+3)) : Prop :=
    ∃ (tip : ZMod (m+3)) (T : ClosedPolygon 0),
      tip-1 ≠ base ∧ tip ≠ base ∧
      range T.vertex = ({P.vertex (tip-1),P.vertex tip,P.vertex (tip+1)} : Set Plane) ∧
      inside T.carrier ⊆ inside P.carrier ∧
      (openSegment ℝ (P.vertex (tip-1)) (P.vertex (tip+1)) ⊆ inside P.carrier ∨
        (P.vertex (tip-1) = P.vertex (base+1) ∧ P.vertex (tip+1) = P.vertex base))

private theorem cyclic_triangle_near_indices (i j : ZMod (0+3)) :
    j = i-1 ∨ j = i ∨ j = i+1 := by
  let d := (j-i).val
  have hd : d < 3 := ZMod.val_lt _
  have hD : (d : ZMod (0+3)) = j-i := ZMod.natCast_zmod_val _
  have h₂ : (2 : ZMod (0+3)) = -1 := by decide
  have h : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rcases h with h | h | h
  · right
    left
    rw [h,Nat.cast_zero] at hD
    exact (sub_eq_zero.mp hD.symm)
  · right
    right
    rw [h,Nat.cast_one] at hD
    linear_combination -hD
  · left
    rw [h,show ((2 : ℕ) : ZMod (0+3)) = 2 from rfl,h₂] at hD
    linear_combination -hD

private theorem triangle_has_ear_away_from (P : ClosedPolygon 0) (base : ZMod (0+3)) :
    HasLabelledEarAwayFrom P base := by
  let i := base-1
  have hOne : (1 : ZMod (0+3)) ≠ 0 := by decide
  have hTwo : (2 : ZMod (0+3)) ≠ 0 := by decide
  have hSwap : (2 : ZMod (0+3)) = -1 := by decide
  have hNext : i+1 = base := sub_add_cancel _ _
  have hPred : i-1 = base+1 := by
    calc
      _ = base - 2 := by dsimp only [i]; abel
      _ = _ := by rw [hSwap,sub_neg_eq_add]
  have hTip : i ≠ base := by
    intro h
    exact hOne (by dsimp only [i] at h; linear_combination -h)
  have hPrev : i-1 ≠ base := by
    rw [hPred]
    intro h
    exact hOne (by linear_combination h)
  refine ⟨i,P,hPrev,hTip,?_,Subset.rfl,Or.inr ⟨congrArg P.vertex hPred,congrArg P.vertex hNext⟩⟩
  ext z
  constructor
  · rintro ⟨j,rfl⟩
    rcases cyclic_triangle_near_indices i j with rfl | rfl | rfl <;> simp
  · intro hz
    simp only [mem_insert_iff,mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact mem_range_self _
    · exact mem_range_self _
    · exact mem_range_self _

private theorem diagonal_with_original_forward_bounds
    {m : ℕ} (P : ClosedPolygon m) (hm : 0 < m) :
    ∃ (a : ZMod (m+3)) (l : ℕ), 2 ≤ l ∧ l ≤ m+1 ∧
      openSegment ℝ (P.vertex a) (P.vertex (a + (l : ZMod (m+3)))) ⊆ inside P.carrier := by
  obtain ⟨a,b,hNe,hPred,hSucc,hD⟩ := exists_closed_polygon_internal_diagonal hm P
  let l := (b-a).val
  have h₀ : (l : ZMod (m+3)) = b-a := ZMod.natCast_zmod_val _
  have hNext : a + (l : ZMod (m+3)) = b := by rw [h₀]; abel
  have hL : l < m+3 := ZMod.val_lt _
  have hLow : 2 ≤ l := by
    by_contra! h
    have he : l = 0 ∨ l = 1 := by omega
    rcases he with h | h
    · exact hNe (by simpa only [h,Nat.cast_zero,add_zero] using hNext.symm)
    · exact hSucc (by simpa only [h,Nat.cast_one] using hNext.symm)
  have hHigh : l ≤ m+1 := by
    by_contra! h
    have hEq : l = m+2 := by omega
    have hClosing : (l : ZMod (m+3)) + 1 = 0 := by rw [hEq,polygon_closing_index_succ]
    have hNeg : (l : ZMod (m+3)) = -1 := eq_neg_iff_add_eq_zero.mpr hClosing
    exact hPred (by simpa only [hNeg,sub_eq_add_neg] using hNext.symm)
  exact ⟨a,l,hLow,hHigh,hNext.symm ▸ hD⟩

private theorem ear_in_labelled_child_away_from_parent_edge
    {m r : ℕ} (P : ClosedPolygon m) (Q : ClosedPolygon r) (a base : ZMod (m+3))
    (hV : ∀ i : ZMod (r+3), Q.vertex i = P.vertex (a + (i.val : ZMod (m+3))))
    (hInside : inside Q.carrier ⊆ inside P.carrier)
    (hD : openSegment ℝ (P.vertex a) (P.vertex (a + ((r+2 : ℕ) : ZMod (m+3)))) ⊆ inside P.carrier)
    (hNot : ∀ j < r+2, a + (j : ZMod (m+3)) ≠ base)
    (hEar : HasLabelledEarAwayFrom Q ((r+2 : ℕ) : ZMod (r+3))) :
    HasLabelledEarAwayFrom P base := by
  obtain ⟨i,T,hi',hi,hT,hI,hTriangle⟩ := hEar
  let f (j : ZMod (r+3)) := a + (j.val : ZMod (m+3))
  obtain ⟨_,hHi,hLo,hPred,hNext⟩ := polygon_child_nondegenerate_tip_indices m r a i hi hi'
  have hPrev' : f (i-1) = f i-1 := hPred
  have hNext' : f (i+1) = f i+1 := hNext
  have hV0 : Q.vertex (i-1) = P.vertex (f i-1) := (hV (i-1)).trans (congrArg P.vertex hPrev')
  have hV1 : Q.vertex i = P.vertex (f i) := hV i
  have hV2 : Q.vertex (i+1) = P.vertex (f i+1) := (hV (i+1)).trans (congrArg P.vertex hNext')
  have hC₀ : f i-1 ≠ base := hPrev' ▸ hNot (i-1).val hLo
  have hC₁ : f i ≠ base := hNot i.val (by omega)
  refine ⟨f i,T,hC₀,hC₁,?_,hI.trans hInside,Or.inl ?_⟩
  · rw [hT,hV0,hV1,hV2]
  rw [←hV0,←hV2]
  rcases hTriangle with h | ⟨hFirst,hLast⟩
  · exact h.trans hInside
  · rw [hFirst,hLast,polygon_closing_index_succ,hV,hV,ZMod.val_zero,Nat.cast_zero,add_zero,
      ZMod.val_natCast_of_lt (by omega : r+2 < r+3)]
    exact hD

/-- The original cyclic order singles out an ear away from any
prescribed edge, while the triangle remains in the actual Jordan side. -/
theorem exists_labelled_polygon_ear_avoiding_given_edge :
    ∀ m (P : ClosedPolygon m), ClosedPolygon.AllTriplesNoncollinear P →
      ∀ base : ZMod (m+3), HasLabelledEarAwayFrom P base := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro P hGP base
    by_cases hZero : m = 0
    · subst m
      exact triangle_has_ear_away_from P base
    obtain ⟨a,l,hLow,hHigh,hDiag⟩ := diagonal_with_original_forward_bounds P (Nat.pos_of_ne_zero hZero)
    obtain ⟨r,s,hM,hL⟩ : ∃ r s : ℕ, m = r+s+1 ∧ l = r+2 := by
      exact ⟨l-2,m+1-l,by omega,by omega⟩
    subst l
    subst m
    let b := a + ((r+2 : ℕ) : ZMod ((r+s+1)+3))
    have hB : b + ((s+2 : ℕ) : ZMod ((r+s+1)+3)) = a := by
      let N := r+s+1+3
      have hZ : ((r+2 : ℕ) : ZMod N) + ((s+2 : ℕ) : ZMod N) = 0 := by
        calc
          _ = ((r+2+(s+2) : ℕ) : ZMod N) := (Nat.cast_add _ _).symm
          _ = (N : ZMod N) := congrArg (fun j : ℕ => (j : ZMod N)) (by dsimp [N]; omega)
          _ = 0 := ZMod.natCast_self _
      change a + ((r+2 : ℕ) : ZMod N) + ((s+2 : ℕ) : ZMod N) = a
      exact (add_assoc _ _ _).trans (by rw [hZ,add_zero])
    have hDiag₂ : openSegment ℝ (P.vertex b) (P.vertex (b + ((s+2 : ℕ) : ZMod ((r+s+1)+3)))) ⊆
        inside P.carrier := by
      rw [hB,openSegment_symm]
      exact hDiag
    obtain ⟨L,R,hL,hR,hVL,hVR,_,_,hSides,_,_⟩ := exists_labelled_polygon_children P hGP a hDiag
    have hInL : inside L.carrier ⊆ inside P.carrier :=
      fun x hx => (hSides.symm ▸ (show x ∈ inside L.carrier ∪ inside R.carrier from Or.inl hx)).1
    have hInR : inside R.carrier ⊆ inside P.carrier :=
      fun x hx => (hSides.symm ▸ (show x ∈ inside L.carrier ∪ inside R.carrier from Or.inr hx)).1
    have hDis := polygon_diagonal_forward_edge_indices_disjoint (r+s+1) (r+2) a (by omega)
    have hLen : r+s+1+3-(r+2) = s+2 := by omega
    have hSide := polygon_diagonal_forward_edge_cover (r+s+1) (r+2) a base (by omega)
    rcases hSide with hA | hB
    · apply ear_in_labelled_child_away_from_parent_edge P R b base hVR hInR hDiag₂
      · intro j hj he
        exact disjoint_left.mp hDis hA ⟨j,by omega,he.symm⟩
      · exact ih s (by omega) R hR _
    · apply ear_in_labelled_child_away_from_parent_edge P L a base hVL hInL hDiag
      · intro j hj he
        exact disjoint_left.mp hDis ⟨j,hj,he.symm⟩ hB
      · exact ih r (by omega) L hL _


end WP.Spectral.RelativeGeodesic

end

section

/-! The normalized closed triangle and its three exact boundary edges. -/

noncomputable section
set_option autoImplicit false

open Metric Set
open scoped Topology

namespace WP.Spectral.RelativeGeodesic

def standardConvexTriangle : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}

private def standardOpenTriangle : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1}

private theorem convex_standardConvexTriangle : Convex ℝ standardConvexTriangle := by
  intro x hx y hy a b ha hb hab
  change 0 ≤ a * x.1 + b * y.1 ∧ 0 ≤ a * x.2 + b * y.2 ∧
    a * x.1 + b * y.1 + (a * x.2 + b * y.2) ≤ 1
  refine ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
    add_nonneg (mul_nonneg ha hx.2.1) (mul_nonneg hb hy.2.1), ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left hx.2.2 ha, mul_le_mul_of_nonneg_left hy.2.2 hb]

private theorem isClosed_standardConvexTriangle : IsClosed standardConvexTriangle :=
  (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le (continuous_fst.add continuous_snd) continuous_const))

private theorem isOpen_standardOpenTriangle : IsOpen standardOpenTriangle :=
  (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))

private theorem lineMap_standard_edge0 (s : ℝ) :
    AffineMap.lineMap (0 : ℝ × ℝ) (1,0) s = (s,0) := by
  simp [AffineMap.lineMap_apply_module]

private theorem lineMap_standard_edge1 (s : ℝ) :
    AffineMap.lineMap (0 : ℝ × ℝ) (0,1) s = (0,s) := by
  simp [AffineMap.lineMap_apply_module]

private theorem lineMap_standard_edge2 (s : ℝ) :
    AffineMap.lineMap ((1,0) : ℝ × ℝ) (0,1) s = (1-s,s) := by
  simp [AffineMap.lineMap_apply_module]

theorem convexHull_standard_triangle_vertices :
    convexHull ℝ ({(0,0), (1,0), (0,1)} : Set (ℝ × ℝ)) = standardConvexTriangle := by
  let C := convexHull ℝ ({(0,0), (1,0), (0,1)} : Set (ℝ × ℝ))
  have hT : {(0,0), (1,0), (0,1)} ⊆ standardConvexTriangle := by
    intro x hx
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> norm_num [standardConvexTriangle]
  have h₀ : (0,0) ∈ C := subset_convexHull _ _ (by simp)
  have h₁ : (1,0) ∈ C := subset_convexHull _ _ (by simp)
  have h₂ : (0,1) ∈ C := subset_convexHull _ _ (by simp)
  have hC : Convex ℝ C := convex_convexHull _ _
  refine Subset.antisymm (convexHull_min hT convex_standardConvexTriangle) ?_
  rintro ⟨x,y⟩ hxy
  change 0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 1 at hxy
  by_cases hy : y = 1
  · subst y
    have hX : x = 0 := by linarith [hxy.1,hxy.2.2]
    simpa only [hX] using h₂
  have hy₀ : y ∈ Icc (0 : ℝ) 1 := ⟨hxy.2.1, by linarith[hxy.1,hxy.2.2]⟩
  have hy₁ : 0 < 1-y := sub_pos.mpr (lt_of_le_of_ne hy₀.2 hy)
  let q : ℝ × ℝ := (x/(1-y), 0)
  have hQ : q ∈ C := by
    apply hC.segment_subset h₀ h₁
    rw [segment_eq_image_lineMap]
    refine ⟨x/(1-y), ⟨div_nonneg hxy.1 hy₁.le, (div_le_iff₀ hy₁).mpr ?_⟩, ?_⟩
    · linarith [hxy.2.2]
    exact lineMap_standard_edge0 _
  apply hC.segment_subset hQ h₂
  rw [segment_eq_image_lineMap]
  refine ⟨y,hy₀,?_⟩
  rw [AffineMap.lineMap_apply_module]
  ext
  · change (1-y)*(x/(1-y)) + y*0 = x
    rw [mul_zero,add_zero,mul_div_cancel₀ _ hy₁.ne']
  · change (1-y)*0 + y*1 = y
    ring

private theorem interior_standardConvexTriangle :
    interior standardConvexTriangle = standardOpenTriangle := by
  apply Subset.antisymm ?_ (interior_maximal ?_ isOpen_standardOpenTriangle)
  · rintro ⟨x,y⟩ h
    have hT : (x,y) ∈ standardConvexTriangle := interior_subset h
    change 0 ≤ x ∧ 0 ≤ y ∧ x+y ≤ 1 at hT
    have hN : standardConvexTriangle ∈ 𝓝 (x,y) := mem_interior_iff_mem_nhds.mp h
    obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp hN
    change 0 < x ∧ 0 < y ∧ x+y < 1
    refine ⟨lt_of_le_of_ne hT.1 ?_, lt_of_le_of_ne hT.2.1 ?_, lt_of_le_of_ne hT.2.2 ?_⟩
    · intro eh
      have hB : (x-r/2,y) ∈ ball (x,y) r := by
        rw [mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq,
          show x-r/2-x = -(r/2) by ring, abs_neg, abs_of_pos (half_pos hr)]
        exact half_lt_self hr
      have hX : 0 ≤ x-r/2 := (hBall hB).1
      linarith
    · intro eh
      have hB : (x,y-r/2) ∈ ball (x,y) r := by
        rw [mem_ball, Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq,
          show y-r/2-y = -(r/2) by ring, abs_neg, abs_of_pos (half_pos hr)]
        exact half_lt_self hr
      have hY : 0 ≤ y-r/2 := (hBall hB).2.1
      linarith
    · intro eh
      have hB : (x+r/2,y) ∈ ball (x,y) r := by
        rw [mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq,
          show x+r/2-x = r/2 by ring, abs_of_pos (half_pos hr)]
        exact half_lt_self hr
      have hX : x+r/2+y ≤ 1 := (hBall hB).2.2
      linarith
  · rintro _ ⟨h₀,h₁,h₂⟩
    exact ⟨h₀.le,h₁.le,h₂.le⟩

/-- The standard triangle has nonempty interior. -/
theorem standardConvexTriangle_interior_nonempty : (interior standardConvexTriangle).Nonempty := by
  rw [interior_standardConvexTriangle]
  exact ⟨(1/4,1/4), by norm_num [standardOpenTriangle]⟩

/-- The frontier consists of exactly the three standard closed edges. -/
theorem frontier_standardConvexTriangle :
    frontier standardConvexTriangle =
      segment ℝ (0 : ℝ × ℝ) (1,0) ∪ segment ℝ (0 : ℝ × ℝ) (0,1) ∪
        segment ℝ ((1,0) : ℝ × ℝ) (0,1) := by
  rw [isClosed_standardConvexTriangle.frontier_eq, interior_standardConvexTriangle,
    segment_eq_image_lineMap, segment_eq_image_lineMap, segment_eq_image_lineMap]
  ext ⟨x,y⟩
  constructor
  · rintro ⟨hT,hO⟩
    change 0 ≤ x ∧ 0 ≤ y ∧ x+y ≤ 1 at hT
    change ¬ (0 < x ∧ 0 < y ∧ x+y < 1) at hO
    by_cases hx : x = 0
    · subst x
      exact Or.inl (Or.inr ⟨y, ⟨hT.2.1, by linarith [hT.2.2]⟩, lineMap_standard_edge1 _⟩)
    by_cases hy : y = 0
    · subst y
      exact Or.inl (Or.inl ⟨x, ⟨hT.1, by linarith [hT.2.2]⟩, lineMap_standard_edge0 _⟩)
    have hXY : x+y = 1 := le_antisymm hT.2.2 (le_of_not_gt fun h =>
      hO ⟨lt_of_le_of_ne hT.1 (fun he => hx he.symm),lt_of_le_of_ne hT.2.1 (fun he => hy he.symm),h⟩)
    refine Or.inr ⟨y, ⟨hT.2.1, by linarith [hT.1]⟩, ?_⟩
    rw [lineMap_standard_edge2, show 1-y=x by linarith]
  · rintro ((⟨s,hs,h⟩ | ⟨s,hs,h⟩) | ⟨s,hs,h⟩)
    · rw [lineMap_standard_edge0] at h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      refine ⟨⟨hs.1,le_rfl,by linarith [hs.2]⟩, fun h => ?_⟩
      exact (lt_irrefl 0) h.2.1
    · rw [lineMap_standard_edge1] at h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      refine ⟨⟨le_rfl,hs.1,by linarith [hs.2]⟩, fun h => ?_⟩
      exact (lt_irrefl 0) h.1
    · rw [lineMap_standard_edge2] at h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      refine ⟨⟨sub_nonneg.mpr hs.2,hs.1,by linarith⟩, fun h => ?_⟩
      have H := h.2.2
      change 1-s+s < 1 at H
      linarith


end WP.Spectral.RelativeGeodesic

end

section

/-! For an actual three-vertex closed polygon, its Jordan closure is the
literal closed triangle spanned by those original vertices. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

open Set Schoenflies

namespace WP.Spectral.RelativeGeodesic

private theorem triangle_cyclic_index_cases (i : ZMod (0+3)) : i = 0 ∨ i = 1 ∨ i = 2 := by
  have hi := ZMod.natCast_zmod_val i
  have h := ZMod.val_lt i
  change i.val < 3 at h
  have he : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
  rcases he with he | he | he
  · exact Or.inl (by simpa [he] using hi.symm)
  · exact Or.inr (Or.inl (by simpa [he] using hi.symm))
  · exact Or.inr (Or.inr (by simpa [he] using hi.symm))

/-- A labelled three-vertex polygon has the exact frontier, interior,
and closed region of its original Euclidean convex hull. -/
theorem closed_triangle_polygon_jordan_closure_eq_convexHull (P : ClosedPolygon 0) :
    let T := convexHull ℝ (range P.vertex)
    frontier T = P.carrier ∧ interior T = inside P.carrier ∧ closure (inside P.carrier) = T := by
  let T := convexHull ℝ (range P.vertex)
  obtain ⟨e,h₀,hPrev,h₁⟩ := exists_affine_coordinates_of_closed_polygon_corner P 0
  have h2 : e (P.vertex 2) = (1,0) := by
    have he : (0 : ZMod (0+3)) - 1 = 2 := by decide
    rwa [he] at hPrev
  have h1 : e (P.vertex 1) = (0,1) := by simpa only [zero_add] using h₁
  have h0 : e (P.vertex 0) = (0,0) := h₀
  have hV : e '' range P.vertex = ({(0,0),(1,0),(0,1)} : Set (ℝ×ℝ)) := by
    ext z
    constructor
    · rintro ⟨_, ⟨i,rfl⟩,rfl⟩
      rcases triangle_cyclic_index_cases i with rfl | rfl | rfl
      · simp [h0]
      · simp [h1]
      · simp [h2]
    · intro hz
      simp only [mem_insert_iff, mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · exact ⟨P.vertex 0,mem_range_self 0,h0⟩
      · exact ⟨P.vertex 2,mem_range_self 2,h2⟩
      · exact ⟨P.vertex 1,mem_range_self 1,h1⟩
  have hT : e.toHomeomorph '' T = standardConvexTriangle := by
    change e.toAffineEquiv.toAffineMap '' convexHull ℝ (range P.vertex) = standardConvexTriangle
    rw [AffineMap.image_convexHull]
    change convexHull ℝ (e '' range P.vertex) = standardConvexTriangle
    rw [hV,convexHull_standard_triangle_vertices]
  have hEdge (i : ZMod (0+3)) : e '' P.edge i =
      segment ℝ (e (P.vertex i)) (e (P.vertex (i+1))) := by
    change e.toAffineEquiv.toAffineMap '' segment ℝ (P.vertex i) (P.vertex (i+1)) = _
    rw [image_segment]
    rfl
  have hE0 : e '' P.edge 0 = segment ℝ (0 : ℝ×ℝ) (0,1) := by
    simpa only [zero_add,h₀,h1] using hEdge 0
  have hE1 : e '' P.edge 1 = segment ℝ (0,1) ((1,0) : ℝ×ℝ) := by
    have h : (1 : ZMod (0+3)) + 1 = 2 := by decide
    simpa only [h,h1,h2] using hEdge 1
  have hE2 : e '' P.edge 2 = segment ℝ (1,0) (0 : ℝ×ℝ) := by
    have h : (2 : ZMod (0+3)) + 1 = 0 := by decide
    simpa only [h,h2,h₀] using hEdge 2
  have hE₁ : e '' P.edge 1 = segment ℝ ((1,0) : ℝ×ℝ) (0,1) :=
    hE1.trans (segment_symm ℝ ((0,1) : ℝ×ℝ) (1,0))
  have hE₂ : e '' P.edge 2 = segment ℝ (0 : ℝ×ℝ) (1,0) :=
    hE2.trans (segment_symm ℝ ((1,0) : ℝ×ℝ) 0)
  have hCE : e.toHomeomorph '' P.carrier = frontier standardConvexTriangle := by
    change e '' (⋃ i, P.edge i) = _
    rw [image_iUnion,frontier_standardConvexTriangle]
    ext z
    constructor
    · intro hz
      obtain ⟨i,hi⟩ := mem_iUnion.mp hz
      rcases triangle_cyclic_index_cases i with rfl | rfl | rfl
      · exact Or.inl (Or.inr (hE0 ▸ hi))
      · exact Or.inr (hE₁ ▸ hi)
      · exact Or.inl (Or.inl (hE₂ ▸ hi))
    · rintro ((hz | hz) | hz)
      · exact mem_iUnion.mpr ⟨2,hE₂.symm ▸ hz⟩
      · exact mem_iUnion.mpr ⟨0,hE0.symm ▸ hz⟩
      · exact mem_iUnion.mpr ⟨1,hE₁.symm ▸ hz⟩
  have hFr : frontier T = P.carrier := by
    apply (Set.image_injective.mpr e.toHomeomorph.injective)
    rw [e.toHomeomorph.image_frontier,hT,hCE]
  have hClosedT : IsClosed T := ((Set.finite_range P.vertex).isCompact_convexHull (𝕜 := ℝ)).isClosed
  have hBoundT : Bornology.IsBounded T := ((Set.finite_range P.vertex).isCompact_convexHull (𝕜 := ℝ)).isBounded
  have hTIN : (interior T).Nonempty := by
    have h := standardConvexTriangle_interior_nonempty
    rw [← hT, ← e.toHomeomorph.image_interior] at h
    exact h.of_image
  have hSep := P.isSeparating_carrier
  have hParts : P.carrierᶜ = interior T ∪ Tᶜ := by
    rw [←hFr,compl_frontier_eq_union_interior,hClosedT.isOpen_compl.interior_eq]
  have hPartsDisj : Disjoint (interior T) Tᶜ := disjoint_compl_right_iff_subset.mpr interior_subset
  have hOut : outside P.carrier ⊆ Tᶜ := by
    rcases hSep.isConnected_outside.isPreconnected.subset_or_subset
      isOpen_interior hClosedT.isOpen_compl hPartsDisj (hParts ▸ outside_subset_compl : outside P.carrier ⊆ _) with h | h
    · exact (hSep.not_isBounded_outside (hBoundT.subset (h.trans interior_subset))).elim
    · exact h
  have hIn : interior T ⊆ inside P.carrier := by
    intro z hz
    have hComp : z ∈ P.carrierᶜ := hParts.symm ▸ (show z ∈ interior T ∪ Tᶜ from Or.inl hz)
    rw [← inside_union_outside] at hComp
    rcases hComp with h | h
    · exact h
    · exact (hOut h (interior_subset hz)).elim
  have hI₁ : inside P.carrier ⊆ interior T := by
    rcases hSep.isConnected_inside.isPreconnected.subset_or_subset
      isOpen_interior hClosedT.isOpen_compl hPartsDisj (hParts ▸ inside_subset_compl : inside P.carrier ⊆ _) with h | h
    · exact h
    · obtain ⟨z,hz⟩ := hTIN
      exact (h (hIn hz) (interior_subset hz)).elim
  have hI := Subset.antisymm hIn hI₁
  refine ⟨hFr,hI,?_⟩
  rw [← hI, (convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior hTIN,
    hClosedT.closure_eq]


end WP.Spectral.RelativeGeodesic

end

section

/-! A labelled triangular ear is clean along the original polygon arc
when the prescribed base edge is omitted. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Set Schoenflies

namespace WP.Spectral.RelativeGeodesic

private theorem open_segment_of_closed_segment_without_endpoints
    {p q x : Plane} (hx : x ∈ segment ℝ p q) (hp : x ≠ p) (hq : x ≠ q) :
    x ∈ openSegment ℝ p q := by
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨u,hu,rfl⟩ := hx
  have h0 : u ≠ 0 := by
    intro he
    apply hp
    rw [he,AffineMap.lineMap_apply_zero]
  have h1 : u ≠ 1 := by
    intro he
    apply hq
    rw [he,AffineMap.lineMap_apply_one]
  rw [openSegment_eq_image_lineMap]
  exact ⟨u, ⟨lt_of_le_of_ne hu.1 h0.symm,lt_of_le_of_ne hu.2 h1⟩,rfl⟩

private theorem original_triangle_carrier_subset_edges
    (T : ClosedPolygon 0) (a b c : Plane)
    (hT : range T.vertex = ({a,b,c} : Set Plane)) :
    T.carrier ⊆ segment ℝ a b ∪ segment ℝ b c ∪ segment ℝ a c := by
  intro z hz
  obtain ⟨j,hj⟩ := mem_iUnion.mp hz
  have h0 : T.vertex j ∈ ({a,b,c} : Set Plane) := hT ▸ mem_range_self j
  have h1 : T.vertex (j+1) ∈ ({a,b,c} : Set Plane) := hT ▸ mem_range_self (j+1)
  simp only [mem_insert_iff,mem_singleton_iff] at h0 h1
  change z ∈ segment ℝ (T.vertex j) (T.vertex (j+1)) at hj
  rw [mem_union,mem_union]
  rcases h0 with ha | hb | hc <;> rcases h1 with ha' | hb' | hc'
  · exact (T.vertex_ne (i := j) (ha.trans ha'.symm)).elim
  · exact Or.inl (Or.inl (ha ▸ hb' ▸ hj))
  · exact Or.inr (ha ▸ hc' ▸ hj)
  · exact Or.inl (Or.inl (by rw [segment_symm]; exact hb ▸ ha' ▸ hj))
  · exact (T.vertex_ne (i := j) (hb.trans hb'.symm)).elim
  · exact Or.inl (Or.inr (hb ▸ hc' ▸ hj))
  · exact Or.inr (by rw [segment_symm]; exact hc ▸ ha' ▸ hj)
  · exact Or.inl (Or.inr (by rw [segment_symm]; exact hc ▸ hb' ▸ hj))
  · exact (T.vertex_ne (i := j) (hc.trans hc'.symm)).elim

/-- The labelled Jordan witness gives the clean closed triangle in the
literal old polygon. -/
theorem convex_triangle_is_clean_for_labelled_ear
    {m : ℕ} (P : ClosedPolygon m) (base i : ZMod (m+3)) (T : ClosedPolygon 0)
    (hT : range T.vertex = ({P.vertex (i-1),P.vertex i,P.vertex (i+1)} : Set Plane))
    (hTI : inside T.carrier ⊆ inside P.carrier)
    (hAlt : openSegment ℝ (P.vertex (i-1)) (P.vertex (i+1)) ⊆ inside P.carrier ∨
      (P.vertex (i-1) = P.vertex (base+1) ∧ P.vertex (i+1) = P.vertex base)) :
    let K := convexHull ℝ ({P.vertex (i-1),P.vertex i,P.vertex (i+1)} : Set Plane)
    K ⊆ closure (inside P.carrier) ∧ P.carrier ∩ K ⊆ P.edge (i-1) ∪ P.edge i ∪ P.edge base := by
  let a := P.vertex (i-1)
  let b := P.vertex i
  let c := P.vertex (i+1)
  let K := convexHull ℝ ({a,b,c} : Set Plane)
  obtain ⟨_,_,hK⟩ := closed_triangle_polygon_jordan_closure_eq_convexHull T
  have hK' : closure (inside T.carrier) = K := by rw [hK,hT]
  have hE₁ : P.edge (i-1) = segment ℝ a b := by
    rw [ClosedPolygon.edge,sub_add_cancel]
  have hE₂ : P.edge i = segment ℝ b c := rfl
  constructor
  · change K ⊆ closure (inside P.carrier)
    rw [←hK']
    exact closure_mono hTI
  · rintro z ⟨hzP,hzK⟩
    change z ∈ K at hzK
    rw [←hK'] at hzK
    have hzT : z ∈ T.carrier := by
      have hNo : z ∉ inside T.carrier := fun h => (hTI h).1 hzP
      rw [←T.isSeparating_carrier.frontier_inside,T.isSeparating_carrier.isOpen_inside.frontier_eq]
      exact ⟨hzK,hNo⟩
    have hEdges := original_triangle_carrier_subset_edges T a b c hT hzT
    rcases hEdges with (h | h) | h
    · exact Or.inl (Or.inl (hE₁.symm ▸ h))
    · exact Or.inl (Or.inr (hE₂.symm ▸ h))
    · rcases hAlt with ho | ⟨hA,hC⟩
      · by_cases ha : z = a
        · exact Or.inl (Or.inl (hE₁.symm ▸ ha.symm ▸ left_mem_segment ℝ a b))
        by_cases hc : z = c
        · exact Or.inl (Or.inr (hE₂.symm ▸ hc.symm ▸ right_mem_segment ℝ b c))
        exact ((ho (open_segment_of_closed_segment_without_endpoints h ha hc)).1 hzP).elim
      · have hB : segment ℝ a c = P.edge base := by
          change segment ℝ (P.vertex (i-1)) (P.vertex (i+1)) = _
          rw [hA,hC,segment_symm,ClosedPolygon.edge]
        exact Or.inr (hB ▸ h)

/-- When the third side lies inside the original polygon, the closed
ear can meet its original boundary only along its two original sides. -/
theorem convex_labelled_ear_meets_only_adjacent_original_edges
    {m : ℕ} (P : ClosedPolygon m) (i : ZMod (m+3)) (T : ClosedPolygon 0)
    (hT : range T.vertex = ({P.vertex (i-1),P.vertex i,P.vertex (i+1)} : Set Plane))
    (hTI : inside T.carrier ⊆ inside P.carrier)
    (hD : openSegment ℝ (P.vertex (i-1)) (P.vertex (i+1)) ⊆ inside P.carrier) :
    P.carrier ∩ convexHull ℝ ({P.vertex (i-1),P.vertex i,P.vertex (i+1)} : Set Plane) ⊆
      P.edge (i-1) ∪ P.edge i := by
  let a := P.vertex (i-1)
  let b := P.vertex i
  let c := P.vertex (i+1)
  obtain ⟨_,_,hK⟩ := closed_triangle_polygon_jordan_closure_eq_convexHull T
  rw [←hT,←hK]
  rintro z ⟨hzP,hzK⟩
  have hzT : z ∈ T.carrier := by
    have hNo : z ∉ inside T.carrier := fun h => (hTI h).1 hzP
    rw [←T.isSeparating_carrier.frontier_inside,T.isSeparating_carrier.isOpen_inside.frontier_eq]
    exact ⟨hzK,hNo⟩
  have hE₁ : P.edge (i-1) = segment ℝ a b := by rw [ClosedPolygon.edge,sub_add_cancel]
  have hE₂ : P.edge i = segment ℝ b c := rfl
  rcases original_triangle_carrier_subset_edges T a b c hT hzT with (h | h) | h
  · exact Or.inl (hE₁.symm ▸ h)
  · exact Or.inr (hE₂.symm ▸ h)
  by_cases ha : z = a
  · exact Or.inl (hE₁.symm ▸ ha.symm ▸ left_mem_segment ℝ a b)
  by_cases hc : z = c
  · exact Or.inr (hE₂.symm ▸ hc.symm ▸ right_mem_segment ℝ b c)
  exact ((hD (open_segment_of_closed_segment_without_endpoints h ha hc)).1 hzP).elim

/-- The closed ear triangle lies in the original closed region, and
meets every retained original edge only along its two ear sides. -/
theorem exists_clean_convex_polygon_ear_avoiding_given_edge
    {m : ℕ} (P : ClosedPolygon m) (hGP : ClosedPolygon.AllTriplesNoncollinear P)
    (base : ZMod (m+3)) :
    ∃ tip : ZMod (m+3), tip-1 ≠ base ∧ tip ≠ base ∧
      let T := convexHull ℝ ({P.vertex (tip-1),P.vertex tip,P.vertex (tip+1)} : Set Plane)
      T ⊆ closure (inside P.carrier) ∧
      P.carrier ∩ T ⊆ P.edge (tip-1) ∪ P.edge tip ∪ P.edge base := by
  obtain ⟨i,T,hi₀,hi,hT,hTI,hAlt⟩ := exists_labelled_polygon_ear_avoiding_given_edge m P hGP base
  exact ⟨i,hi₀,hi,convex_triangle_is_clean_for_labelled_ear P base i T hT hTI hAlt⟩


end WP.Spectral.RelativeGeodesic

end

section

/-! Removing a labelled ear preserves the original base edge and the
cyclic order of every remaining original vertex. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

open Set Schoenflies

namespace WP.Spectral.RelativeGeodesic

private theorem labelled_ear_third_side_is_inner_for_nontriangle
    {m : ℕ} (hm : 0 < m) (P : ClosedPolygon m) (tip base : ZMod (m+3))
    (h : openSegment ℝ (P.vertex (tip-1)) (P.vertex (tip+1)) ⊆ inside P.carrier ∨
      (P.vertex (tip-1) = P.vertex (base+1) ∧ P.vertex (tip+1) = P.vertex base)) :
    openSegment ℝ (P.vertex (tip-1)) (P.vertex (tip+1)) ⊆ inside P.carrier := by
  rcases h with h | ⟨h₁,h₂⟩
  · exact h
  have hEq₁ := P.vertex_inj h₁
  have hEq₂ := P.vertex_inj h₂
  have hn : (3 : ZMod (m+3)) = 0 := by linear_combination -hEq₁ + hEq₂
  have hn' := congrArg ZMod.val hn
  rw [show (3 : ZMod (m+3)) = ((3 : ℕ) : ZMod (m+3)) from rfl,
    ZMod.val_natCast_of_lt (by omega : 3 < m+3),ZMod.val_zero] at hn'
  omega

/-- After removing a clean ear, the remaining polygon is labelled by
all original vertices except the removed tip, with the original base
edge still present in its original orientation. -/
theorem exists_polygon_after_removing_labelled_ear
    {r : ℕ} (P : ClosedPolygon (r+1)) (hGP : ClosedPolygon.AllTriplesNoncollinear P)
    (base : ZMod (r+1+3)) :
    ∃ (tip : ZMod (r+1+3)) (Q : ClosedPolygon r) (newBase : ZMod (r+3)),
      tip-1 ≠ base ∧ tip ≠ base ∧
      ClosedPolygon.AllTriplesNoncollinear Q ∧
      (∀ i : ZMod (r+3), Q.vertex i = P.vertex (tip+1 + (i.val : ZMod (r+1+3)))) ∧
      range Q.vertex = range P.vertex \ {P.vertex tip} ∧
      Q.vertex newBase = P.vertex base ∧ Q.vertex (newBase+1) = P.vertex (base+1) ∧
      openSegment ℝ (P.vertex (tip-1)) (P.vertex (tip+1)) ⊆ inside P.carrier ∧
      inside Q.carrier ⊆ inside P.carrier ∧
      let K := convexHull ℝ ({P.vertex (tip-1),P.vertex tip,P.vertex (tip+1)} : Set Plane)
      K ⊆ closure (inside P.carrier) ∧
      P.carrier ∩ K ⊆ P.edge (tip-1) ∪ P.edge tip := by
  obtain ⟨tip,T,hPred,hTip,hT,hTI,hAlt⟩ := exists_labelled_polygon_ear_avoiding_given_edge (r+1) P hGP base
  let a := tip-1
  let b := tip+1
  have hStep : a + ((0+2 : ℕ) : ZMod (r+1+3)) = b := by
    change tip-1+2 = tip+1
    ring
  have hD : openSegment ℝ (P.vertex a) (P.vertex b) ⊆ inside P.carrier :=
    labelled_ear_third_side_is_inner_for_nontriangle (by omega) P tip base hAlt
  have hWrap : b + ((r+2 : ℕ) : ZMod (r+1+3)) = a := by
    have hZero : ((r+2 : ℕ) : ZMod (r+1+3)) + 2 = 0 := by
      calc
        _ = ((r+2+2 : ℕ) : ZMod (r+1+3)) := (Nat.cast_add _ _).symm
        _ = 0 := ZMod.natCast_self _
    apply add_right_cancel (b := 2)
    calc
      _ = b + (((r+2 : ℕ) : ZMod (r+1+3)) + 2) := add_assoc _ _ _
      _ = b := by rw [hZero,add_zero]
      _ = a + 2 := hStep.symm
  have hD' : openSegment ℝ (P.vertex b)
      (P.vertex (b + ((r+2 : ℕ) : ZMod ((r+0+1)+3)))) ⊆ inside P.carrier := by
    rw [hWrap,openSegment_symm]
    exact hD
  obtain ⟨Q,L,hQ,_,hLabels,_,_,_,hSides,_,_⟩ :=
    exists_labelled_polygon_children (j := r) (k := 0) P hGP b hD'
  have hQInside : inside Q.carrier ⊆ inside P.carrier := fun x hx =>
    (hSides.symm ▸ (show x ∈ inside Q.carrier ∪ inside L.carrier from Or.inl hx)).1
  have hLast : b + ((r+1+2 : ℕ) : ZMod (r+1+3)) = tip := by
    have h := polygon_closing_index_succ (r+1)
    change tip+1 + ((r+1+2 : ℕ) : ZMod (r+1+3)) = tip
    calc
      _ = tip + (((r+1+2 : ℕ) : ZMod (r+1+3))+1) := by abel
      _ = _ := by rw [h,add_zero]
  have hRange : range Q.vertex = range P.vertex \ {P.vertex tip} := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      rw [hLabels i]
      refine ⟨mem_range_self _,fun h => ?_⟩
      have he := P.vertex_inj h
      have h' : (i.val : ZMod (r+1+3)) = ((r+1+2 : ℕ) : ZMod (r+1+3)) :=
        add_left_cancel (he.trans hLast.symm)
      have hVal := congrArg ZMod.val h'
      have hLt : i.val < r+3 := ZMod.val_lt _
      rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_natCast_of_lt (by omega : r+1+2 < r+1+3)] at hVal
      omega
    · rintro ⟨⟨i,rfl⟩,hi⟩
      let j := (i-b).val
      have hj : j < r+1+3 := ZMod.val_lt _
      have hJ : (j : ZMod (r+1+3)) = i-b := ZMod.natCast_zmod_val _
      have hIt : b + (j : ZMod (r+1+3)) = i := by rw [hJ]; abel
      have hSmall : j < r+3 := by
        by_contra! h
        have hEq : j = r+1+2 := by omega
        have hEq' := congrArg (fun n : ℕ => (n : ZMod (r+1+3))) hEq
        have hTip' : i = tip := hIt.symm.trans ((congrArg (b+·) hEq').trans hLast)
        exact hi (congrArg P.vertex hTip')
      let u : ZMod (r+3) := j
      have hu : u.val = j := ZMod.val_natCast_of_lt hSmall
      exact ⟨u,by rw [hLabels u,hu,hIt]⟩
  rcases polygon_diagonal_forward_edge_cover (r+1) 2 a base (by omega) with h | ⟨j,hJ,hBase⟩
  · obtain ⟨j,hJ,hBase⟩ := h
    have h : j = 0 ∨ j = 1 := by omega
    rcases h with rfl | rfl
    · exact (hPred (by simpa only [a,Nat.cast_zero,add_zero] using hBase.symm)).elim
    · exact (hTip (by simpa only [a,Nat.cast_one,sub_add_cancel] using hBase.symm)).elim
  have hJ' : j < r+2 := by omega
  have hB : base = b + (j : ZMod (r+1+3)) := by simpa only [hStep] using hBase
  let newBase : ZMod (r+3) := j
  have hu : newBase.val = j := ZMod.val_natCast_of_lt (by omega)
  have hu' : (newBase+1).val = j+1 := by
    have hRaw : newBase+1 = ((j+1 : ℕ) : ZMod (r+3)) := by
      dsimp only [newBase]
      rw [Nat.cast_add,Nat.cast_one]
    rw [hRaw,ZMod.val_natCast_of_lt (by omega)]
  have hV₀ : Q.vertex newBase = P.vertex base := by rw [hLabels newBase,hu,←hB]
  have hV₁ : Q.vertex (newBase+1) = P.vertex (base+1) := by
    rw [hLabels (newBase+1),hu',Nat.cast_add,Nat.cast_one,hB]
    exact congrArg P.vertex (add_assoc _ _ _).symm
  exact ⟨tip,Q,newBase,hPred,hTip,hQ,hLabels,hRange,hV₀,hV₁,hD,hQInside,
    (convex_triangle_is_clean_for_labelled_ear P base tip T hT hTI hAlt).1,
    convex_labelled_ear_meets_only_adjacent_original_edges P tip T hT hTI hD⟩


end WP.Spectral.RelativeGeodesic

end

section

/-! A finite sequence of exact clean ear removals, with the original
chosen boundary edge retained through the final triangle. -/

noncomputable section
set_option autoImplicit false

open Set Schoenflies

namespace WP.Spectral.RelativeGeodesic

/-- A labelled simple polygon together with the boundary edge retained
through an ear reduction. -/
structure PolygonWithBase where
  size : ℕ
  polygon : ClosedPolygon size
  base : ZMod (size+3)

/-- A single clean ear removal preserves the remaining original vertex
labels, the outward Jordan side, and both endpoints of the base edge. -/
def PolygonWithBase.peel (P Q : PolygonWithBase) : Prop :=
    P.size = Q.size+1 ∧
    ∃ tip : ZMod (P.size+3), tip-1 ≠ P.base ∧ tip ≠ P.base ∧
      (∀ i : ZMod (Q.size+3), Q.polygon.vertex i = P.polygon.vertex (tip+1 + (i.val : ZMod (P.size+3)))) ∧
      range Q.polygon.vertex = range P.polygon.vertex \ {P.polygon.vertex tip} ∧
      Q.polygon.vertex Q.base = P.polygon.vertex P.base ∧
      Q.polygon.vertex (Q.base+1) = P.polygon.vertex (P.base+1) ∧
      openSegment ℝ (P.polygon.vertex (tip-1)) (P.polygon.vertex (tip+1)) ⊆ inside P.polygon.carrier ∧
      inside Q.polygon.carrier ⊆ inside P.polygon.carrier ∧
      let K := convexHull ℝ ({P.polygon.vertex (tip-1),P.polygon.vertex tip,P.polygon.vertex (tip+1)} : Set Plane)
      K ⊆ closure (inside P.polygon.carrier) ∧ P.polygon.carrier ∩ K ⊆
        P.polygon.edge (tip-1) ∪ P.polygon.edge tip

/-- Repeated actual clean ear removal ends in a triangle retaining the
prescribed original base and both of its ordered endpoints. -/
theorem exists_finite_labelled_polygon_ear_reduction :
    ∀ m (P : ClosedPolygon m), ClosedPolygon.AllTriplesNoncollinear P →
      ∀ base : ZMod (m+3), ∃ T : ClosedPolygon 0, ∃ endBase : ZMod (0+3),
        Relation.ReflTransGen PolygonWithBase.peel ⟨m,P,base⟩ ⟨0,T,endBase⟩ ∧
        T.vertex endBase = P.vertex base ∧ T.vertex (endBase+1) = P.vertex (base+1) := by
  intro m
  induction m with
  | zero =>
    intro P _ base
    exact ⟨P,base,Relation.ReflTransGen.refl,rfl,rfl⟩
  | succ m ih =>
    intro P hP base
    obtain ⟨tip,Q,b,hi₀,hi,hGP,hLabels,hRange,hFirst,hLast,hD,hI,hK⟩ :=
      exists_polygon_after_removing_labelled_ear P hP base
    obtain ⟨T,c,hTrace,hC₀,hC₁⟩ := ih Q hGP b
    have hStep : PolygonWithBase.peel ⟨m+1,P,base⟩ ⟨m,Q,b⟩ :=
      ⟨rfl,tip,hi₀,hi,hLabels,hRange,hFirst,hLast,hD,hI,hK⟩
    exact ⟨T,c,hTrace.head hStep,hC₀.trans hFirst,hC₁.trans hLast⟩


end WP.Spectral.RelativeGeodesic

end

section

/-! Relative to the retained base, deleting an ear removes exactly one
entry from the original linear order of parameter vertices. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace WP.Spectral.RelativeGeodesic

/-- Starting after the retained base, the child's indices are the old
indices with the tip deleted. In particular, all other old times can be
inherited in their literal increasing order. -/
theorem labelled_ear_removal_linear_order
    (r : ℕ) (base tip : ZMod (r+1+3)) (childBase : ZMod (r+3))
    (hTip₀ : tip-1 ≠ base) (hTip₁ : tip ≠ base)
    (hBase : tip+1+(childBase.val : ZMod (r+1+3)) = base)
    (j : ℕ) (hj : j < r+3) :
    let k := (tip-(base+1)).val
    let old := if j < k then j else j+1
    1 ≤ k ∧ k ≤ r+2 ∧
      tip+1+((childBase+1+(j : ZMod (r+3))).val : ZMod (r+1+3)) =
        base+1+(old : ZMod (r+1+3)) := by
  let N := r+1+3
  let k := (tip-(base+1)).val
  have hK : k < N := ZMod.val_lt _
  have hK' : (k : ZMod N) = tip-(base+1) := ZMod.natCast_zmod_val _
  have hTip : tip = base+1+(k : ZMod N) := by rw [hK']; abel
  have hL : ((r+1+2 : ℕ) : ZMod N) = -1 :=
    eq_neg_iff_add_eq_zero.mpr (polygon_closing_index_succ (r+1))
  have hk₁ : 1 ≤ k := by
    by_contra! h
    have he : k = 0 := by omega
    rw [he,Nat.cast_zero,add_zero] at hTip
    exact hTip₀ (by rw [hTip,add_sub_cancel_right])
  have hk₂ : k ≤ r+2 := by
    by_contra! h
    have he : k = r+1+2 := by dsimp only [N] at hK; omega
    have hCast := congrArg (fun u : ℕ => (u : ZMod N)) he
    rw [hCast,hL,add_neg_cancel_right] at hTip
    exact hTip₁ hTip
  have hN : ((r+2 : ℕ) : ZMod N) + 2 = 0 := by
    calc
      _ = ((r+2+2 : ℕ) : ZMod N) := (Nat.cast_add _ _).symm
      _ = 0 := ZMod.natCast_self _
  have hVal : childBase.val = r+2-k := by
    have hEq : (childBase.val : ZMod N) = ((r+2-k : ℕ) : ZMod N) := by
      rw [Nat.cast_sub hk₂]
      rw [hTip] at hBase
      linear_combination hBase-hN
    have h := congrArg ZMod.val hEq
    have hC : childBase.val < r+3 := ZMod.val_lt _
    rw [ZMod.val_natCast_of_lt (by dsimp only [N]; omega),
      ZMod.val_natCast_of_lt (by dsimp only [N]; omega)] at h
    exact h
  have hVal' : (childBase+1).val = r+3-k := by
    have hOne : (1 : ZMod (r+3)).val = 1 := by
      simpa only [Nat.cast_one] using ZMod.val_natCast_of_lt (show 1 < r+3 by omega)
    have hlt : childBase.val + (1 : ZMod (r+3)).val < r+3 := by rw [hVal,hOne]; omega
    rw [ZMod.val_add_of_lt hlt,hVal,hOne]
    omega
  have hShift :
      tip+1+((r+3-k : ℕ) : ZMod N) = base+1 := by
    have hSum : r+3-k = childBase.val+1 := by rw [hVal]; omega
    have hCast := congrArg (fun u : ℕ => (u : ZMod N)) hSum
    calc
      _ = tip+1+((childBase.val+1 : ℕ) : ZMod N) := congrArg (tip+1+·) hCast
      _ = _ := by rw [Nat.cast_add,Nat.cast_one,←add_assoc,hBase]
  have hJ : ((j : ℕ) : ZMod (r+3)).val = j := ZMod.val_natCast_of_lt hj
  have hNew (i : ℕ) :
      (childBase+1+(i : ZMod (r+3))).val = ((r+3-k)+i)%(r+3) := by
    by_cases hi : i < r+3
    · rw [ZMod.val_add,hVal',ZMod.val_natCast_of_lt hi]
    · rw [ZMod.val_add,hVal',ZMod.val_natCast]
      exact Nat.add_mod_mod _ _ _
  refine ⟨hk₁,hk₂,?_⟩
  change tip+1+((childBase+1+(j : ZMod (r+3))).val : ZMod N) =
    base+1+((if j < k then j else j+1 : ℕ) : ZMod N)
  by_cases h : j < k
  · have hIf : (if j < k then j else j+1) = j := by simp [h]
    rw [hIf,hNew,Nat.mod_eq_of_lt (by omega : r+3-k+j < r+3),Nat.cast_add,←add_assoc,hShift]
  · have hG : r+3 ≤ (r+3-k)+j := by omega
    have hlt : (r+3-k+j)-(r+3) < r+3 := by omega
    have hMod : (r+3-k+j)%(r+3) = (r+3-k+j)-(r+3) :=
      (Nat.mod_eq_sub_mod hG).trans (Nat.mod_eq_of_lt hlt)
    have hIf : (if j < k then j else j+1) = j+1 := by simp [h]
    have hCastN : ((r+3 : ℕ) : ZMod N) = -1 := hL
    have hJ' : ((j+1 : ℕ) : ZMod N) = (j : ZMod N)+1 := by simp
    rw [hIf,hNew,hMod,Nat.cast_sub hG,Nat.cast_add (r+3-k) j,hCastN,hJ']
    linear_combination hShift


end WP.Spectral.RelativeGeodesic

end
