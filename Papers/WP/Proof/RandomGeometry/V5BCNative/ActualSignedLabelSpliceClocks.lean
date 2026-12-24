import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualContourSignedLabelJumps
import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourEdgeLabels

/-! The genuine reflected ordinary contour selects the corresponding
signed edge label by its exact integer visit clock, including both endpoints. -/

noncomputable section
set_option autoImplicit false

open scoped unitInterval

namespace WP.V5.Brownian.BC

open Common Set WP.V5.Brownian.BC.Geometry

/-- Integer index picked by the physical left - first label convention. -/
def originalSignedLabelVisitIndex (D : ℕ) (s : I) : ℕ :=
  min (D - ⌈(D : ℝ) * (1 - (s : ℝ))⌉₊) (D - 1)

theorem originalSignedLabelVisitIndex_lt (D : ℕ) (hD : 0 < D) (s : I) :
    originalSignedLabelVisitIndex D s < D :=
  (min_le_right ..).trans_lt (by omega)

/-- On original unit time a longer contour clock differs by at most
exactly the number of added visits, even at a corner. -/
theorem original_signed_label_visit_index_difference (D M : ℕ) (s : I) :
    originalSignedLabelVisitIndex D s ≤ originalSignedLabelVisitIndex (D + M) s ∧
      originalSignedLabelVisitIndex (D + M) s ≤ originalSignedLabelVisitIndex D s + M := by
  let y : ℝ := 1 - (s : ℝ)
  have hy : 0 ≤ y := sub_nonneg.mpr s.property.2
  have hy' : y ≤ 1 := by dsimp [y]; linarith [s.property.1]
  have hD : 0 ≤ (D : ℝ) * y := mul_nonneg (Nat.cast_nonneg _) hy
  have hF : ⌈(D : ℝ) * y⌉₊ ≤ D := by
    exact Nat.ceil_le.mpr (by simpa using mul_le_mul_of_nonneg_left hy' (Nat.cast_nonneg D))
  have hF' : ⌈((D + M : ℕ) : ℝ) * y⌉₊ ≤ D + M := by
    exact Nat.ceil_le.mpr (by simpa using mul_le_mul_of_nonneg_left hy' (Nat.cast_nonneg (D + M)))
  have hL : ⌈(D : ℝ) * y⌉₊ ≤ ⌈((D + M : ℕ) : ℝ) * y⌉₊ := by
    apply Nat.ceil_mono
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right D M) hy
  have hU : ⌈((D + M : ℕ) : ℝ) * y⌉₊ ≤ ⌈(D : ℝ) * y⌉₊ + M := by
    rw [← Nat.ceil_add_natCast hD]
    apply Nat.ceil_mono
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hy' (Nat.cast_nonneg (α:=ℝ) M)]
  change min (D - ⌈(D : ℝ) * y⌉₊) (D - 1) ≤
      min (D + M - ⌈((D + M : ℕ) : ℝ) * y⌉₊) (D + M - 1) ∧ _
  unfold originalSignedLabelVisitIndex
  change _ ∧ min (D + M - ⌈((D + M : ℕ) : ℝ) * y⌉₊) (D + M - 1) ≤
      min (D - ⌈(D : ℝ) * y⌉₊) (D - 1) + M
  omega

/-- Read the original signed DFS edge on the original real unit time. -/
def finiteSignedLabelVisitValue (t : FiniteTree) (s : I) : ℝ :=
  let L := finiteContourSignedVisitLabels t
  L[originalSignedLabelVisitIndex L.length s]?.getD 0

/-- The exact signed list reading agrees at every time with the original
published left - first step path, including switches and the terminal endpoint. -/
theorem finiteSignedLabelVisitValue_eq_actualOrdinaryContourLabelValue
    (t : StrictFiniteTree 0) (s : I) :
    finiteSignedLabelVisitValue t.val s = actualOrdinaryContourLabelValue t s := by
  let D := (finiteContourEdgeVisits t.val).length
  let y := (D : ℝ) * (1 - (s : ℝ))
  let a := ⌈y⌉₊
  have hd : 0 < D := by
    dsimp [D]
    rw [finiteContourEdgeVisits_length]
    have := t.val.1.numLeaves_pos
    omega
  have hCeil : a ≤ D := Nat.ceil_le.mpr (by dsimp [y]; nlinarith [s.property.1])
  have hRev : a - 1 < (finiteContourOppositeVisits t.val).length := by
    rw [finiteContourOppositeVisits_length]
    omega
  let j : Fin D := ⟨a - 1,by omega⟩
  let i := j.rev
  have hi : i.val = originalSignedLabelVisitIndex D s := by
    change D - ((a - 1) + 1) = min (D - a) (D - 1)
    omega
  have hQ := finiteContourOppositeVisits_get t.val i
  have hIdx : i.rev.cast (finiteContourOppositeVisits_length t.val).symm = ⟨a - 1,hRev⟩ := by
    apply Fin.ext
    simp [i,j]
  rw [hIdx] at hQ
  have hAddr := congrArg Prod.fst hQ
  dsimp only [finiteSignedLabelVisitValue,finiteContourSignedVisitLabels]
  rw [List.length_map,← hi,List.getElem?_map]
  rw [actualOrdinaryContourLabelValue,actualOppositeContourLabelValue,
    actualOppositeContourEdgeLabel,finiteOppositeVisitAt]
  change ((finiteContourEdgeVisits t.val)[i.val]?.map _).getD 0 = _
  have hJ : ⌈((finiteContourOppositeVisits t.val).length : ℝ) *
      (unitInterval.symm s : ℝ)⌉₊ = a := by rw [finiteContourOppositeVisits_length]; rfl
  rw [hJ,List.getElem?_eq_getElem i.isLt,List.getElem?_eq_getElem hRev]
  simp only [Option.map_some,Option.getD_some]
  exact congrArg (fun p : List Bool => ((trace (.inl t.val) p).map Prod.snd).getD 0)
    hAddr.symm

end WP.V5.Brownian.BC
