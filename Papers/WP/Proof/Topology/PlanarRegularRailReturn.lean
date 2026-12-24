import Math.Analysis.AnchoredSecantArc
import Math.Analysis.RelativeSmoothPolygonArc
import Math.Analysis.RoundedSecantArc
import Math.Analysis.StablePolygonVertexMotion
import Papers.WP.Proof.Topology.PlanarPolygonRailPlacement
import Vendor.PlanarJordan.Schoenflies.CrosscutCells
import Vendor.PlanarJordan.Schoenflies.Graph.Redrawing
import Vendor.PlanarJordan.Schoenflies.JordanClosed
import Vendor.PlanarJordan.Schoenflies.Realization

/-! Regular original plane returns with strict sides and the same original parameter. -/

section

/-! The exact old rail and a fine secant replacement of an arbitrary
smooth return bound a simple polygon in the prescribed sheet. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Metric Set Schoenflies

namespace WP.Spectral.RelativeGeodesic

private def secantTail (w : ℕ → Plane) : ℕ → List Plane
  | 0 => []
  | n + 1 => secantTail w n ++ [w (n + 1)]

@[simp] private theorem lastP_secantTail (w : ℕ → Plane) (n : ℕ) :
    lastP (w 0) (secantTail w n) = w n := by
  cases n with
  | zero => rfl
  | succ n => exact lastP_append _ _ _

private theorem polygonal_secant_arc_closed_by_segment
    (q p : ℝ → Plane) (t : ℕ → ℝ) (ht : StrictMono t) (n : ℕ)
    (hStart : p (t 0) = q (t 0))
    (hEdges : ∀ i < n, p '' Icc (t i) (t (i + 1)) = segment ℝ (q (t i)) (q (t (i + 1)))) :
    IsPolygonal (p '' Icc (t 0) (t n) ∪ segment ℝ (q (t 0)) (q (t n))) := by
  let w := q ∘ t
  have hPrefix : ∀ j ≤ n, p '' Icc (t 0) (t j) = poly (w 0 :: secantTail w j) := by
    intro j hj
    induction j with
    | zero =>
      rw [Icc_self, image_singleton, hStart]
      rfl
    | succ j ih =>
      have hJ : t 0 ≤ t j := ht.monotone (Nat.zero_le j)
      have hNext : t j ≤ t (j + 1) := (ht (Nat.lt_succ_self _)).le
      have hUnion : Icc (t 0) (t j) ∪ Icc (t j) (t (j + 1)) = Icc (t 0) (t (j + 1)) := by
        apply Subset.antisymm
        · exact union_subset (Icc_subset_Icc_right hNext) (Icc_subset_Icc_left hJ)
        · intro x hx
          rcases le_total x (t j) with h | h
          · exact Or.inl ⟨hx.1, h⟩
          · exact Or.inr ⟨h, hx.2⟩
      rw [← hUnion, image_union, ih (by omega), hEdges j (by omega)]
      change _ = poly (w 0 :: (secantTail w j ++ [w (j + 1)]))
      rw [poly_snoc, lastP_secantTail]
      rfl
  refine ⟨w 0 :: (secantTail w n ++ [w 0]), ?_⟩
  rw [hPrefix n le_rfl, poly_snoc, lastP_secantTail, segment_symm ℝ (w n) (w 0)]
  rfl

/-- A polygon wholly in a sheet with connected unbounded exterior has
its entire bounded closed region in the same sheet. -/
theorem closed_polygon_region_subset_of_unbounded_exterior {m : ℕ}
    (P : ClosedPolygon m) (U : Set Plane) (hP : P.carrier ⊆ U)
    (hConn : IsPreconnected Uᶜ) (hUnbounded : ¬ Bornology.IsBounded Uᶜ) :
    closure (inside P.carrier) ⊆ U := by
  let C := P.carrier
  have hSep := jordan_curve_theorem P.isJordanCurve_carrier
  have hRegions : IsRegionPair C (inside C) (outside C) := Or.inl ⟨rfl, rfl⟩
  have hSub : Uᶜ ⊆ inside C ∪ outside C := by
    rw [hRegions.union_eq]
    exact compl_subset_compl.mpr hP
  have hExt : Uᶜ ⊆ outside C :=
    (hConn.subset_or_subset hSep.isOpen_inside hSep.isOpen_outside hRegions.disjoint hSub).resolve_left
      (fun h => hUnbounded (hSep.isBounded_inside.subset h))
  rw [(IsRegionOf.inside C).closure_eq hSep]
  apply union_subset _ hP
  intro z hz
  by_contra hNot
  exact disjoint_left.mp hRegions.disjoint hz (hExt hNot)

end WP.Spectral.RelativeGeodesic

end

section

/-! The original affine cells preserve the signs of their selected
physical rail samples before rounding. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Function Set

namespace WP.Spectral.RelativeGeodesic

private theorem linear_lt_at_lineMap
    (L : ℂ →L[ℝ] ℝ) (p q : ℂ) {r s : ℝ}
    (hs : s ∈ Icc 0 1) (hp : L p ≤ r) (hq : L q ≤ r)
    (hStrict : (L p < r ∧ s < 1) ∨ (L q < r ∧ 0 < s)) :
    L (AffineMap.lineMap p q s) < r := by
  rw [AffineMap.lineMap_apply_module,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  rcases hStrict with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
  · nlinarith [mul_pos (sub_pos.mpr h₁) (sub_pos.mpr h₀),mul_nonneg hs.1 (sub_nonneg.mpr hq)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr hp),mul_pos h₁ (sub_pos.mpr h₀)]

private theorem linear_gt_at_lineMap
    (L : ℂ →L[ℝ] ℝ) (p q : ℂ) {r s : ℝ}
    (hs : s ∈ Icc 0 1) (hp : r ≤ L p) (hq : r ≤ L q)
    (hStrict : (r < L p ∧ s < 1) ∨ (r < L q ∧ 0 < s)) :
    r < L (AffineMap.lineMap p q s) := by
  have h : (-L) (AffineMap.lineMap p q s) < -r :=
    linear_lt_at_lineMap (-L) p q hs (by simpa only [neg_apply,neg_le_neg_iff] using hp)
      (by simpa only [neg_apply,neg_le_neg_iff] using hq)
      (by simpa only [neg_apply,neg_lt_neg_iff] using hStrict)
  simpa only [neg_apply,neg_lt_neg_iff] using h

/-- Two selected original rail feet and the signs of the remaining
literal sample vertices give exactly the strict sides needed by the
timed Jordan polygon and its exterior tails. -/
theorem timed_polyline_strict_sides_of_sample_rail_signs
    (t : ℕ → ℝ) (ht : StrictMono t) (n k m : ℕ) (hM : k+m+2 ≤ n+1)
    (p : ℝ → ℂ) (L : ℂ →L[ℝ] ℝ) (r : ℝ)
    (hFine : ∀ j ≤ n, ∀ x ∈ Icc (t j) (t (j+1)),
      p x = AffineMap.lineMap (p (t j)) (p (t (j+1))) ((x-t j)/(t (j+1)-t j)))
    (hFoot₀ : L (p (t k)) = r) (hFoot₁ : L (p (t (k+m+2))) = r)
    (hIn : ∀ j, k<j → j<k+m+2 → r < L (p (t j)))
    (hOut : ∀ j ≤ n+1, j<k ∨ k+m+2<j → L (p (t j)) < r) :
    (∀ x ∈ Ioo (t k) (t (k+m+2)), r < L (p x)) ∧
      ∀ x ∈ Icc (t 0) (t (n+1)), x ∉ Icc (t k) (t (k+m+2)) → L (p x) < r := by
  have hJ (x : ℝ) (hx : x ∈ Ioo (t k) (t (k+m+2))) :
      x ∈ Icc (t 0) (t (n+1)) :=
    ⟨(ht.monotone (Nat.zero_le _)).trans hx.1.le,hx.2.le.trans (ht.monotone hM)⟩
  have hOnCell (x : ℝ) (hx : x ∈ Icc (t 0) (t (n+1))) :
      ∃ j ≤ n, ∃ s ∈ Icc (0 : ℝ) 1,
        x ∈ Icc (t j) (t (j+1)) ∧ p x = AffineMap.lineMap (p (t j)) (p (t (j+1))) s ∧
        ((s=0 ↔ x=t j) ∧ (s=1 ↔ x=t (j+1))) := by
    obtain ⟨j,hj,hx'⟩ := exists_cell_of_finite_parameter_partition t (n+1) (by omega) x hx
    let s := (x-t j)/(t (j+1)-t j)
    have h := sub_pos.mpr (ht (Nat.lt_succ_self j))
    refine ⟨j,by omega,s,⟨div_nonneg (sub_nonneg.mpr hx'.1) h.le,
      (div_le_one h).mpr (sub_le_sub_right hx'.2 _)⟩,hx',hFine j (by omega) x hx',?_,?_⟩
    · simp [s,h.ne',sub_eq_zero]
    · change (x-t j)/(t (j+1)-t j)=1 ↔ x=t (j+1)
      rw [div_eq_iff h.ne',one_mul,sub_left_inj]
  constructor
  · intro x hx
    obtain ⟨j,hj,s,hs,hCell,hP,hZero,hOne⟩ := hOnCell x (hJ x hx)
    have hFirst : k ≤ j := by
      by_contra! H
      exact hx.1.not_ge (hCell.2.trans (ht.monotone (by omega)))
    have hLast : j < k+m+2 := by
      by_contra! H
      exact hx.2.not_ge ((ht.monotone H).trans hCell.1)
    have hLeft : r ≤ L (p (t j)) := by
      rcases eq_or_lt_of_le hFirst with he | hl
      · rw [←he,hFoot₀]
      exact (hIn j hl hLast).le
    have hRight : r ≤ L (p (t (j+1))) := by
      rcases eq_or_lt_of_le (show j+1≤k+m+2 by omega) with he | hl
      · rw [he,hFoot₁]
      exact (hIn (j+1) (by omega) hl).le
    rw [hP]
    apply linear_gt_at_lineMap L _ _ hs hLeft hRight
    by_cases h : k<j
    · by_cases h' : s<1
      · exact Or.inl ⟨hIn j h hLast,h'⟩
      have hOne' : s=1 := hs.2.antisymm (le_of_not_gt h')
      have hj' : j+1<k+m+2 := by
        by_contra! H
        exact hx.2.not_ge ((ht.monotone H).trans_eq (hOne.mp hOne').symm)
      exact Or.inr ⟨hIn _ (by omega) hj',hOne' ▸ zero_lt_one⟩
    have hj' : j=k := by omega
    have hs' : 0<s := lt_of_le_of_ne hs.1 (fun he =>
      hx.1.ne' ((hZero.mp he.symm).trans (congrArg t hj')))
    exact Or.inr ⟨hIn _ (by omega) (by omega),hs'⟩
  intro x hx hX
  obtain ⟨j,hj,s,hs,hCell,hP,hZero,hOne⟩ := hOnCell x hx
  by_cases hu : x<t k
  · have hJ' : j<k := by
      by_contra! H
      exact hu.not_ge ((ht.monotone H).trans hCell.1)
    have hRight : L (p (t (j+1))) ≤ r := by
      rcases eq_or_lt_of_le (show j+1≤k by omega) with he | hl
      · rw [he,hFoot₀]
      exact (hOut (j+1) (by omega) (Or.inl hl)).le
    have hLeft := hOut j (by omega) (Or.inl hJ')
    rw [hP]
    apply linear_lt_at_lineMap L _ _ hs hLeft.le hRight
    by_cases hS : s<1
    · exact Or.inl ⟨hLeft,hS⟩
    have hS' : s=1 := hs.2.antisymm (le_of_not_gt hS)
    have hJ'' : j+1<k := by
      by_contra! H
      exact hu.not_ge ((ht.monotone H).trans_eq (hOne.mp hS').symm)
    exact Or.inr ⟨hOut _ (by omega) (Or.inl hJ''),hS' ▸ zero_lt_one⟩
  have hv : t (k+m+2)<x := lt_of_not_ge (fun h => hX ⟨le_of_not_gt hu,h⟩)
  have hJ' : k+m+2≤j := by
    by_contra! H
    exact hv.not_ge (hCell.2.trans (ht.monotone (by omega)))
  have hLeft : L (p (t j)) ≤ r := by
    rcases eq_or_lt_of_le hJ' with he | hl
    · rw [←he,hFoot₁]
    exact (hOut j (by omega) (Or.inr hl)).le
  have hRight := hOut (j+1) (by omega) (Or.inr (by omega))
  rw [hP]
  apply linear_lt_at_lineMap L _ _ hs hLeft hRight.le
  by_cases hS : 0<s
  · exact Or.inr ⟨hRight,hS⟩
  have hS' : s=0 := (le_of_not_gt hS).antisymm hs.1
  have hJ'' : k+m+2<j := by
    by_contra! H
    exact hv.not_ge ((hZero.mp hS').trans_le (ht.monotone H))
  exact Or.inl ⟨hOut _ (by omega) (Or.inr hJ''),by rw [hS']; exact zero_lt_one⟩


private theorem timed_polyline_above_of_sample_rail_signs
    (t : ℕ → ℝ) (ht : StrictMono t) (n k m : ℕ) (hM : k+m+2 ≤ n+1)
    (p : ℝ → ℂ) (L : ℂ →L[ℝ] ℝ) (r : ℝ)
    (hFine : ∀ j ≤ n, ∀ x ∈ Icc (t j) (t (j+1)),
      p x = AffineMap.lineMap (p (t j)) (p (t (j+1))) ((x-t j)/(t (j+1)-t j)))
    (hFoot₀ : L (p (t k)) = r) (hFoot₁ : L (p (t (k+m+2))) = r)
    (hIn : ∀ j, k<j → j<k+m+2 → r < L (p (t j))) :
    ∀ x ∈ Ioo (t k) (t (k+m+2)), r < L (p x) := by
  have hJ (x : ℝ) (hx : x ∈ Ioo (t k) (t (k+m+2))) :
      x ∈ Icc (t 0) (t (n+1)) :=
    ⟨(ht.monotone (Nat.zero_le _)).trans hx.1.le,hx.2.le.trans (ht.monotone hM)⟩
  have hOnCell (x : ℝ) (hx : x ∈ Icc (t 0) (t (n+1))) :
      ∃ j ≤ n, ∃ s ∈ Icc (0 : ℝ) 1,
        x ∈ Icc (t j) (t (j+1)) ∧ p x = AffineMap.lineMap (p (t j)) (p (t (j+1))) s ∧
        ((s=0 ↔ x=t j) ∧ (s=1 ↔ x=t (j+1))) := by
    obtain ⟨j,hj,hx'⟩ := exists_cell_of_finite_parameter_partition t (n+1) (by omega) x hx
    let s := (x-t j)/(t (j+1)-t j)
    have h := sub_pos.mpr (ht (Nat.lt_succ_self j))
    refine ⟨j,by omega,s,⟨div_nonneg (sub_nonneg.mpr hx'.1) h.le,
      (div_le_one h).mpr (sub_le_sub_right hx'.2 _)⟩,hx',hFine j (by omega) x hx',?_,?_⟩
    · simp [s,h.ne',sub_eq_zero]
    · change (x-t j)/(t (j+1)-t j)=1 ↔ x=t (j+1)
      rw [div_eq_iff h.ne',one_mul,sub_left_inj]
  intro x hx
  obtain ⟨j,hj,s,hs,hCell,hP,hZero,hOne⟩ := hOnCell x (hJ x hx)
  have hFirst : k ≤ j := by
    by_contra! H
    exact hx.1.not_ge (hCell.2.trans (ht.monotone (by omega)))
  have hLast : j < k+m+2 := by
    by_contra! H
    exact hx.2.not_ge ((ht.monotone H).trans hCell.1)
  have hLeft : r ≤ L (p (t j)) := by
    rcases eq_or_lt_of_le hFirst with he | hl
    · rw [←he,hFoot₀]
    exact (hIn j hl hLast).le
  have hRight : r ≤ L (p (t (j+1))) := by
    rcases eq_or_lt_of_le (show j+1≤k+m+2 by omega) with he | hl
    · rw [he,hFoot₁]
    exact (hIn (j+1) (by omega) hl).le
  rw [hP]
  apply linear_gt_at_lineMap L _ _ hs hLeft hRight
  by_cases h : k<j
  · by_cases h' : s<1
    · exact Or.inl ⟨hIn j h hLast,h'⟩
    have hOne' : s=1 := hs.2.antisymm (le_of_not_gt h')
    have hj' : j+1<k+m+2 := by
      by_contra! H
      exact hx.2.not_ge ((ht.monotone H).trans_eq (hOne.mp hOne').symm)
    exact Or.inr ⟨hIn _ (by omega) hj',hOne' ▸ zero_lt_one⟩
  have hj' : j=k := by omega
  have hs' : 0<s := lt_of_le_of_ne hs.1 (fun he =>
    hx.1.ne' ((hZero.mp he.symm).trans (congrArg t hj')))
  exact Or.inr ⟨hIn _ (by omega) (by omega),hs'⟩


end WP.Spectral.RelativeGeodesic

end

section

/-! A regular original return and its two genuine transverse outer
margins supply a timed polygon in the same prescribed plane sheet. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

open Function Metric Set Schoenflies
open scoped ContDiff

namespace WP.Spectral.RelativeGeodesic

private theorem regular_rail_lineMap (p q : ℂ) (x a b : ℝ) :
    AffineMap.lineMap p q ((x-a)/(b-a)) = p+(x-a) • ((b-a)⁻¹ • (q-p)) := by
  rw [AffineMap.lineMap_apply_module,smul_smul,div_eq_mul_inv]
  module

/-- At the original crossing times of a regular return, fine secants can
be made general position with the two exact original feet fixed. The
result is an embedded timed polygon in the same sheet, with the original
strict sides, arbitrarily small position error, and controlled initial
velocities for every sufficiently small common corner rounding. -/
theorem exists_timed_polygon_arc_of_regular_return_with_margins
    (f : ℝ → ℂ) (hf : ContDiff ℝ 1 f) {a u v b η η₀ : ℝ}
    (hau : a < u) (huv : u < v) (hvb : v < b) (hη : 0 < η) (hη₀ : 0 < η₀)
    (hSimple : InjOn f (Icc a b)) (hReg : ∀ x ∈ Icc a b, deriv f x ≠ 0)
    (L : ℂ →L[ℝ] ℝ) (hL : Surjective L) (r : ℝ)
    (hUrail : L (f u)=r) (hVrail : L (f v)=r)
    (hAbove : ∀ x ∈ Ioo u v, r < L (f x))
    (hBelow : ∀ x ∈ Icc a b, x ∉ Icc u v → L (f x) < r)
    (U : Set ℂ) (hU : IsOpen U) (hIn : f '' Icc a b ⊆ U)
    (hRail : segment ℝ (f v) (f u) ⊆ U)
    (hExterior : IsPreconnected (complexToPolygonPlane '' U)ᶜ ∧
      ¬ Bornology.IsBounded (complexToPolygonPlane '' U)ᶜ) :
    ∃ (k : ℕ) (t : ℕ → ℝ) (d : ℝ) (P : PolygonWithBase)
      (B : TimedPolygonArc t (3*k-1) P), 2 < k ∧ StrictMono t ∧ 0 < d ∧
      t 0=a ∧ t k=u ∧ t (2*k)=v ∧ t (3*k)=b ∧
      P.size=k-2 ∧ B.slots=(fun j => k+j) ∧
      ClosedPolygon.AllTriplesNoncollinear P.polygon ∧
      MapsTo B.arc (Icc a b) U ∧ closure (inside P.polygon.carrier) ⊆ complexToPolygonPlane '' U ∧
      (∀ x ∈ Icc a b, ‖B.arc x-f x‖ ≤ η) ∧ B.arc a=f a ∧ B.arc b=f b ∧
      B.arc u=f u ∧ B.arc v=f v ∧
      (∀ x ∈ Icc a b, x ∉ Icc u v → L (B.arc x) < r) ∧
      (∀ i < 3*k, d ≤ t (i+1)-t i) ∧
      ∀ ρ > (0 : ℝ), 8*ρ < d → ∀ i < 3*k, ∀ x ∈ Icc a b, x ∈ Icc (t i-ρ) (t (i+1)+ρ) →
        ‖(t (i+1)-t i)⁻¹ • (B.arc (t (i+1))-B.arc (t i))-deriv f x‖ ≤ η₀ := by
  let e := complexToPolygonPlane
  let J := Icc a b
  have hOldCompact : IsCompact (f '' J) := isCompact_Icc.image hf.continuous
  obtain ⟨ε,hε,hUthick⟩ := hOldCompact.exists_thickening_subset_open hU hIn
  let δ := min (ε/3) (η/2)
  have hδ : 0 < δ := lt_min (by positivity) (half_pos hη)
  have hδ₁ : δ ≤ ε/3 := min_le_left _ _
  have hδ₂ : δ ≤ η/2 := min_le_right _ _
  obtain ⟨μ,hμ,hVel⟩ := exists_mesh_of_nearby_perturbed_secant_velocities f hf (a := a) (b := b) hη₀
  obtain ⟨k,hk,t,p,d,hd,ht,hA,hT₀,hT₁,hB,hGap,hp,_,_,hCell,hNear,hOldTrack⟩ :=
    exists_anchored_fine_secants_of_regular_arc f hf hau huv hvb hδ hμ hSimple hReg
  let n := 3*k-1
  let m := k-2
  let A (j : ℕ) := k+j
  let w (j : ℕ) := f (t j)
  have hn : n+1=3*k := by dsimp [n]; omega
  have hm : k+m+2=2*k := by dsimp [m]; omega
  have hm' : k+(m+2)=2*k := by omega
  have hnB : t (n+1)=b := hn ▸ hB
  have hnPos : 0 < n := by omega
  have hPinj : InjOn p (Icc (t 0) (t (n+1))) := by
    rw [hA,hnB]
    simpa only [one_smul,add_sub_cancel] using hOldTrack 1 ⟨zero_le_one,le_rfl⟩
  have hDepth : ∀ i ≤ n, d ≤ t (i+1)-t i := fun i hi => (hGap i (by omega)).1
  let W (i : ℕ) := if k < i ∧ i < 2*k then {z : ℂ | r < L z} else univ
  have hWO (i : ℕ) : IsOpen (W i) := by
    dsimp only [W]
    split
    · exact isOpen_lt continuous_const L.continuous
    exact isOpen_univ
  have hW (i : ℕ) : w i ∈ W i := by
    dsimp only [W]
    split
    · rename_i hi
      apply hAbove
      rw [←hT₀,←hT₁]
      exact ⟨ht hi.1,ht hi.2⟩
    exact mem_univ _
  obtain ⟨z,q,hFixed,hZ,hGP,hq,hQCells,hNearP,hTrack⟩ :=
    exists_stable_general_position_perturbation_of_anchored_subpolygon
      t ht n hnPos k m (by omega) w p hp hPinj hd hδ (by positivity : 0 < d*η₀/4)
      hDepth (fun i hi => hCell i (by omega)) W hWO hW
  have hQZ (i : ℕ) (hi : i ≤ n+1) : q (t i)=z i := by
    by_cases hi' : i ≤ n
    · rw [hQCells i hi' _ ⟨le_rfl,(ht (Nat.lt_succ_self _)).le⟩,sub_self,zero_smul,add_zero]
    have he : i=n+1 := by omega
    subst i
    rw [hQCells n le_rfl _ ⟨(ht (Nat.lt_succ_self _)).le,le_rfl⟩,smul_smul,
      mul_inv_cancel₀ (sub_ne_zero.mpr (ht (Nat.lt_succ_self _)).ne'),one_smul,add_comm,sub_add_cancel]
  have hQFine (j : ℕ) (hj : j ≤ n) (x : ℝ) (hx : x ∈ Icc (t j) (t (j+1))) :
      q x = AffineMap.lineMap (q (t j)) (q (t (j+1))) ((x-t j)/(t (j+1)-t j)) := by
    rw [hQCells j hj x hx,hQZ j (by omega),hQZ (j+1) (by omega),regular_rail_lineMap]
  have hFoot₀ : q (t k)=f u := by
    rw [hQZ k (by omega),hFixed k (Or.inl le_rfl)]
    exact congrArg f hT₀
  have hFoot₁ : q (t (k+m+2))=f v := by
    rw [hQZ _ (by omega),hFixed _ (Or.inr le_rfl)]
    exact congrArg f (hm ▸ hT₁)
  have hSigns := timed_polyline_strict_sides_of_sample_rail_signs
    t ht n k m (by omega) q L r hQFine
    (hFoot₀.symm ▸ hUrail) (hFoot₁.symm ▸ hVrail)
    (fun j h₀ h₁ => by
      have hz := (hZ j (by omega)).1
      have h' : k < j ∧ j < 2*k := ⟨h₀,by omega⟩
      rw [show W j = {z : ℂ | r < L z} from ite_eq_left h'] at hz
      rw [hQZ j (by omega)]
      exact hz)
    (fun j hj h => by
      have hjx : t j ∈ J := by
        change t j ∈ Icc a b
        rw [←hA,←hnB]
        exact ⟨ht.monotone (Nat.zero_le _),ht.monotone hj⟩
      have hOut : t j ∉ Icc u v := by
        rw [←hT₀,←hT₁,←hm]
        rcases h with h | h
        · exact fun he => (ht h).not_ge he.1
        · exact fun he => (ht h).not_ge he.2
      rw [hQZ j hj,hFixed j (h.imp (·.le) (·.le))]
      exact hBelow _ hjx hOut)
  have hQClose (x : ℝ) (hx : x ∈ J) : ‖q x-f x‖ ≤ 2*δ := by
    have h' : x ∈ Icc (t 0) (t (n+1)) := by rwa [hA,hnB]
    calc
      _ ≤ ‖q x-p x‖ + ‖p x-f x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 2*δ := by linarith [hNearP x h',hNear x hx]
  have hQIn : MapsTo q J U := by
    intro x hx
    apply hUthick (ball_subset_thickening (mem_image_of_mem f hx) ε ?_)
    rw [mem_ball,dist_eq_norm]
    exact (hQClose x hx).trans_lt (by linarith [hδ₁])
  have hQinj : InjOn q (Icc (t 0) (t (n+1))) := by
    simpa only [one_smul,add_sub_cancel] using hTrack 1 ⟨zero_le_one,le_rfl⟩
  have hAmono : StrictMono A := fun i j hij => Nat.add_lt_add_left hij k
  let L' : Plane →L[ℝ] ℝ := L.comp e.symm.toContinuousLinearMap
  have hL' : Surjective L' := hL.comp e.symm.surjective
  have hLin (z : ℂ) : L' (e z)=L z := by
    change L (e.symm (e z))=L z
    rw [e.symm_apply_apply]
  obtain ⟨P,B,hSize,hPGP,hSlots,hArc,hCarrier⟩ :=
    exists_timed_polygon_arc_of_supporting_rail m n t ht A hAmono (by change k+(m+2) ≤ n+1; omega)
      q hq hQinj hQFine
      (fun i hi x hx => by
        have hJ : A i ≤ n := by dsimp [A]; omega
        have hSucc : A i+1 = A (i+1) := by simp [A,Nat.add_assoc]
        have hx' : x ∈ Icc (t (A i)) (t (A i+1)) := by rwa [hSucc]
        rw [hQFine (A i) hJ x hx',hSucc,AffineMap.lineMap_apply_module,AffineMap.lineMap_apply_module,
          map_add,map_smul,map_smul])
      L' hL' r
      (by change L' (e (q (t k)))=r; rw [hLin,hFoot₀,hUrail])
      (by change L' (e (q (t (k+(m+2)))))=r; rw [hLin,←Nat.add_assoc,hFoot₁,hVrail])
      (fun x hx => by
        rw [hLin]
        apply hSigns.1
        change x ∈ Ioo (t k) (t (k+(m+2))) at hx
        simpa only [Nat.add_assoc] using hx)
      (fun x hx hOut => by
        rw [hLin]
        apply hSigns.2 x hx
        change x ∉ Icc (t k) (t (k+(m+2))) at hOut
        simpa only [Nat.add_assoc] using hOut)
      (fun i j l hi hj hl hij hjl hil => by
        rw [←map_sub,←map_sub,complexToPolygonPlane_det,hQZ _ (by dsimp [A]; omega),
          hQZ _ (by dsimp [A]; omega),hQZ _ (by dsimp [A]; omega)]
        exact hGP j i l hj hi hl hij.symm hil hjl)
  have hUcap : closure (inside P.polygon.carrier) ⊆ e '' U := by
    apply closed_polygon_region_subset_of_unbounded_exterior P.polygon _ _ hExterior.1 hExterior.2
    rw [hCarrier]
    apply union_subset
    · rintro _ ⟨x,hx,rfl⟩
      have hIn : x ∈ J := by
        change x ∈ Icc (t k) (t (k+(m+2))) at hx
        rw [hm',hT₀,hT₁] at hx
        exact ⟨hau.le.trans hx.1,hx.2.trans hvb.le⟩
      exact mem_image_of_mem e (hQIn hIn)
    have hl : q (t (A (m+2)))=f v := by
      change q (t (k+(m+2)))=f v
      simpa only [Nat.add_assoc] using hFoot₁
    have hr : q (t (A 0))=f u := by simpa only [A,Nat.add_zero] using hFoot₀
    rw [hl,hr]
    have hImage : e '' segment ℝ (f v) (f u) = segment ℝ (e (f v)) (e (f u)) :=
      image_segment ℝ e.toLinearEquiv.toLinearMap.toAffineMap (f v) (f u)
    exact hImage ▸ image_mono hRail
  refine ⟨k,t,d,P,B,hk,ht,hd,hA,hT₀,hT₁,hB,hSize,hSlots,hPGP,by rw [hArc]; exact hQIn,hUcap,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    rw [hArc]
    exact (hQClose x hx).trans (by linarith [hδ₂])
  · rw [hArc,←hA,hQZ 0 (Nat.zero_le _),hFixed 0 (Or.inl (Nat.zero_le _))]
  · rw [hArc,←hnB,hQZ (n+1) le_rfl,hFixed (n+1) (Or.inr (by omega))]
  · rw [hArc,←hT₀,hFoot₀,hT₀]
  · rw [hArc,←hT₁,←hm,hFoot₁,hm,hT₁]
  · intro x hx hx'
    rw [hArc]
    apply hSigns.2 x (by rwa [hA,hnB])
    rwa [hT₀,hm,hT₁]
  · exact fun i hi => (hGap i hi).1
  · intro ρ hρ hSmall i hi x hx hx'
    rw [hArc,hQZ _ (by omega),hQZ _ (by omega)]
    exact hVel t n ht hA hnB d ρ hd hρ hSmall (fun j hj => hGap j (by omega)) z
      (fun j hj => (hZ j hj).2) i (by omega) x hx hx'


/-- The fine original timed polygon keeps both flat exterior tails
outside its base chord, with the actual initial secant velocities. -/
theorem exists_timed_polygon_arc_of_regular_return_with_level_tails_and_nested_sheets
    (f : ℝ → ℂ) (hf : ContDiff ℝ 1 f) {a u v b η η₀ : ℝ}
    (hau : a < u) (huv : u < v) (hvb : v < b) (hη : 0 < η) (hη₀ : 0 < η₀)
    (hSimple : InjOn f (Icc a b)) (hReg : ∀ x ∈ Icc a b, deriv f x ≠ 0)
    (r : ℝ)
    (hLeft : ∀ x ∈ Icc a u, (f x).im = r) (hRight : ∀ x ∈ Icc v b, (f x).im = r)
    (hAbove : ∀ x ∈ Ioo u v, r < (f x).im)
    (hReA : (f a).re < (f u).re) (hReUV : (f u).re < (f v).re) (hReB : (f v).re < (f b).re)
    (U D : Set ℂ) (hU : IsOpen U) (hD : IsOpen D) (hIn : f '' Icc a b ⊆ U)
    {c d₀ σ : ℝ} (hσ : 0 < σ) (hT : Icc c d₀ ⊆ Icc a b) (hF : Icc u v ⊆ Icc c d₀)
    (hInD : f '' Icc c d₀ ⊆ D) (hRail : segment ℝ (f v) (f u) ⊆ D)
    (hExterior : IsPreconnected (complexToPolygonPlane '' D)ᶜ ∧
      ¬ Bornology.IsBounded (complexToPolygonPlane '' D)ᶜ) :
    ∃ (k : ℕ) (t : ℕ → ℝ) (d : ℝ) (P : PolygonWithBase)
      (B : TimedPolygonArc t (3*k-1) P), 2 < k ∧ StrictMono t ∧ 0 < d ∧
      t 0=a ∧ t k=u ∧ t (2*k)=v ∧ t (3*k)=b ∧
      P.size=k-2 ∧ B.slots=(fun j => k+j) ∧
      ClosedPolygon.AllTriplesNoncollinear P.polygon ∧
      MapsTo B.arc (Icc a b) U ∧ MapsTo B.arc (Icc c d₀) D ∧ closure (inside P.polygon.carrier) ⊆ complexToPolygonPlane '' D ∧
      (∀ x ∈ Icc a b, ‖B.arc x-f x‖ ≤ η) ∧ B.arc a=f a ∧ B.arc b=f b ∧
      B.arc u=f u ∧ B.arc v=f v ∧
      (∀ x ∈ Icc a b, x ∉ Ioo u v → (B.arc x).im = r) ∧
      (∀ i < 3*k, d ≤ t (i+1)-t i ∧ t (i+1)-t i < σ) ∧
      ∀ ρ > (0 : ℝ), 8*ρ < d → ∀ i < 3*k, ∀ x ∈ Icc a b, x ∈ Icc (t i-ρ) (t (i+1)+ρ) →
        ‖(t (i+1)-t i)⁻¹ • (B.arc (t (i+1))-B.arc (t i))-deriv f x‖ ≤ η₀ := by
  let e := complexToPolygonPlane
  let L := Complex.imCLM
  have hL : Surjective L := fun r => ⟨⟨0,r⟩,rfl⟩
  have hUrail : L (f u) = r := hLeft u ⟨hau.le,le_rfl⟩
  have hVrail : L (f v) = r := hRight v ⟨le_rfl,hvb.le⟩
  let J := Icc a b
  have hOldCompact : IsCompact (f '' J) := isCompact_Icc.image hf.continuous
  obtain ⟨ε,hε,hUthick⟩ := hOldCompact.exists_thickening_subset_open hU hIn
  obtain ⟨ε',hε',hDthick⟩ := (isCompact_Icc.image hf.continuous).exists_thickening_subset_open hD hInD
  let δ := min (ε/3) (min (ε'/3) (η/2))
  have hδ : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (half_pos hη))
  have hδ₁ : δ ≤ ε/3 := min_le_left _ _
  have hδ₂ : δ ≤ η/2 := (min_le_right _ _).trans (min_le_right _ _)
  have hδD : δ ≤ ε'/3 := (min_le_right _ _).trans (min_le_left _ _)
  obtain ⟨μ,hμ,hVel⟩ := exists_mesh_of_nearby_perturbed_secant_velocities f hf (a := a) (b := b) hη₀
  obtain ⟨k,hk,t,p,d,hd,ht,hA,hT₀,hT₁,hB,hGap,hp,_,_,hCell,hNear,hOldTrack⟩ :=
    exists_anchored_fine_secants_of_regular_arc f hf hau huv hvb hδ (lt_min hμ hσ) hSimple hReg
  let n := 3*k-1
  let m := k-2
  let A (j : ℕ) := k+j
  let w (j : ℕ) := f (t j)
  have hn : n+1=3*k := by dsimp [n]; omega
  have hm : k+m+2=2*k := by dsimp [m]; omega
  have hm' : k+(m+2)=2*k := by omega
  have hnB : t (n+1)=b := hn ▸ hB
  have hnPos : 0 < n := by omega
  have hPinj : InjOn p (Icc (t 0) (t (n+1))) := by
    rw [hA,hnB]
    simpa only [one_smul,add_sub_cancel] using hOldTrack 1 ⟨zero_le_one,le_rfl⟩
  have hDepth : ∀ i ≤ n, d ≤ t (i+1)-t i := fun i hi => (hGap i (by omega)).1
  let W (i : ℕ) := if k < i ∧ i < 2*k then {z : ℂ | r < L z} else univ
  have hWO (i : ℕ) : IsOpen (W i) := by
    dsimp only [W]
    split
    · exact isOpen_lt continuous_const L.continuous
    exact isOpen_univ
  have hW (i : ℕ) : w i ∈ W i := by
    dsimp only [W]
    split
    · rename_i hi
      apply hAbove
      rw [←hT₀,←hT₁]
      exact ⟨ht hi.1,ht hi.2⟩
    exact mem_univ _
  obtain ⟨z,q,hFixed,hZ,hGP,hq,hQCells,hNearP,hTrack⟩ :=
    exists_stable_general_position_perturbation_of_anchored_subpolygon
      t ht n hnPos k m (by omega) w p hp hPinj hd hδ (by positivity : 0 < d*η₀/4)
      hDepth (fun i hi => hCell i (by omega)) W hWO hW
  have hQZ (i : ℕ) (hi : i ≤ n+1) : q (t i)=z i := by
    by_cases hi' : i ≤ n
    · rw [hQCells i hi' _ ⟨le_rfl,(ht (Nat.lt_succ_self _)).le⟩,sub_self,zero_smul,add_zero]
    have he : i=n+1 := by omega
    subst i
    rw [hQCells n le_rfl _ ⟨(ht (Nat.lt_succ_self _)).le,le_rfl⟩,smul_smul,
      mul_inv_cancel₀ (sub_ne_zero.mpr (ht (Nat.lt_succ_self _)).ne'),one_smul,add_comm,sub_add_cancel]
  have hQFine (j : ℕ) (hj : j ≤ n) (x : ℝ) (hx : x ∈ Icc (t j) (t (j+1))) :
      q x = AffineMap.lineMap (q (t j)) (q (t (j+1))) ((x-t j)/(t (j+1)-t j)) := by
    rw [hQCells j hj x hx,hQZ j (by omega),hQZ (j+1) (by omega),regular_rail_lineMap]
  have hFoot₀ : q (t k)=f u := by
    rw [hQZ k (by omega),hFixed k (Or.inl le_rfl)]
    exact congrArg f hT₀
  have hFoot₁ : q (t (k+m+2))=f v := by
    rw [hQZ _ (by omega),hFixed _ (Or.inr le_rfl)]
    exact congrArg f (hm ▸ hT₁)
  have hSigns := timed_polyline_above_of_sample_rail_signs
    t ht n k m (by omega) q L r hQFine
    (hFoot₀.symm ▸ hUrail) (hFoot₁.symm ▸ hVrail)
    (fun j h₀ h₁ => by
      have hz := (hZ j (by omega)).1
      have h' : k < j ∧ j < 2*k := ⟨h₀,by omega⟩
      rw [show W j = {z : ℂ | r < L z} from ite_eq_left h'] at hz
      rw [hQZ j (by omega)]
      exact hz)
  have hQFootV : q (t (2*k)) = f v := by simpa only [hm] using hFoot₁
  have hQfA : q a = f a := by rw [←hA,hQZ 0 (Nat.zero_le _),hFixed 0 (Or.inl (Nat.zero_le _))]
  have hQfB : q b = f b := by rw [←hnB,hQZ (n+1) le_rfl,hFixed (n+1) (Or.inr (by omega))]
  have hQfU : q u = f u := (congrArg q hT₀.symm).trans hFoot₀
  have hQfV : q v = f v := (congrArg q hT₁.symm).trans hQFootV
  have hLeftVertex (j : ℕ) (hj : j ≤ k) : L (q (t j)) = r := by
    rw [hQZ j (by omega),hFixed j (Or.inl hj)]
    exact hLeft _ ⟨hA ▸ ht.monotone (Nat.zero_le _),hT₀ ▸ ht.monotone hj⟩
  have hRightVertex (j : ℕ) (hj₀ : 2*k ≤ j) (hj₁ : j ≤ n+1) : L (q (t j)) = r := by
    rw [hQZ j hj₁,hFixed j (Or.inr (by omega))]
    exact hRight _ ⟨hT₁ ▸ ht.monotone hj₀,hnB ▸ ht.monotone hj₁⟩
  have hFlatLeft (x : ℝ) (hx : x ∈ Icc a u) : L (q x) = r := by
    by_cases he : x = u
    · rw [he,hQfU,hUrail]
    have hxJ : x ∈ Icc (t 0) (t (n+1)) := by rw [hA,hnB]; exact ⟨hx.1,hx.2.trans (huv.le.trans hvb.le)⟩
    obtain ⟨j,hj,hCell'⟩ := exists_cell_of_finite_parameter_partition t (n+1) (by omega) x hxJ
    have hjk : j < k := by
      by_contra! h
      exact (lt_of_le_of_ne hx.2 he).not_ge (hT₀ ▸ (ht.monotone h).trans hCell'.1)
    rw [hQFine j (by omega) x hCell',AffineMap.lineMap_apply_module,map_add,map_smul,map_smul,
      hLeftVertex j hjk.le,hLeftVertex (j+1) (by omega)]
    simp only [smul_eq_mul]
    ring
  have hFlatRight (x : ℝ) (hx : x ∈ Icc v b) : L (q x) = r := by
    by_cases he : x = v
    · rw [he,hQfV,hVrail]
    have hxJ : x ∈ Icc (t 0) (t (n+1)) := by rw [hA,hnB]; exact ⟨(hau.le.trans huv.le).trans hx.1,hx.2⟩
    obtain ⟨j,hj,hCell'⟩ := exists_cell_of_finite_parameter_partition t (n+1) (by omega) x hxJ
    have hjk : 2*k ≤ j := by
      by_contra! h
      exact (lt_of_le_of_ne hx.1 (Ne.symm he)).not_ge (hT₁ ▸ hCell'.2.trans (ht.monotone (by omega)))
    rw [hQFine j (by omega) x hCell',AffineMap.lineMap_apply_module,map_add,map_smul,map_smul,
      hRightVertex j hjk (by omega),hRightVertex (j+1) (by omega) (by omega)]
    simp only [smul_eq_mul]
    ring
  have hTail (x : ℝ) (hx : x ∈ J) (hOff : x ∉ Ioo u v) : L (q x) = r := by
    rcases not_and_or.mp hOff with ha | hb
    · exact hFlatLeft x ⟨hx.1,le_of_not_gt ha⟩
    · exact hFlatRight x ⟨le_of_not_gt hb,hx.2⟩
  have hQClose (x : ℝ) (hx : x ∈ J) : ‖q x-f x‖ ≤ 2*δ := by
    have h' : x ∈ Icc (t 0) (t (n+1)) := by rwa [hA,hnB]
    calc
      _ ≤ ‖q x-p x‖ + ‖p x-f x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 2*δ := by linarith [hNearP x h',hNear x hx]
  have hQIn : MapsTo q J U := by
    intro x hx
    apply hUthick (ball_subset_thickening (mem_image_of_mem f hx) ε ?_)
    rw [mem_ball,dist_eq_norm]
    exact (hQClose x hx).trans_lt (by linarith [hδ₁])
  have hQInD : MapsTo q (Icc c d₀) D := by
    intro x hx
    apply hDthick (ball_subset_thickening (mem_image_of_mem f hx) ε' ?_)
    rw [mem_ball,dist_eq_norm]
    exact (hQClose x (hT hx)).trans_lt (by linarith [hδD])
  have hQinj : InjOn q (Icc (t 0) (t (n+1))) := by
    simpa only [one_smul,add_sub_cancel] using hTrack 1 ⟨zero_le_one,le_rfl⟩
  have hReTail {c d : ℝ} (hcd : c ≤ d) (hSub : Icc c d ⊆ Icc (t 0) (t (n+1)))
      (hFlat : ∀ x ∈ Icc c d, L (q x) = r) (hAB : (q c).re ≤ (q d).re) :
      StrictMonoOn (fun x => (q x).re) (Icc c d) := by
    apply ContinuousOn.strictMonoOn_of_injOn_Icc hcd hAB (Complex.continuous_re.comp hq).continuousOn
    intro x hx y hy he
    apply hQinj (hSub hx) (hSub hy)
    exact Complex.ext he ((hFlat x hx).trans (hFlat y hy).symm)
  have hSubA : Icc a u ⊆ Icc (t 0) (t (n+1)) := by
    rw [hA,hnB]
    exact Icc_subset_Icc le_rfl (huv.le.trans hvb.le)
  have hSubB : Icc v b ⊆ Icc (t 0) (t (n+1)) := by
    rw [hA,hnB]
    exact Icc_subset_Icc (hau.le.trans huv.le) le_rfl
  have hMonoA : StrictMonoOn (fun x => (q x).re) (Icc a u) :=
    hReTail hau.le hSubA hFlatLeft (by rw [hQfA,hQfU]; exact hReA.le)
  have hMonoB : StrictMonoOn (fun x => (q x).re) (Icc v b) :=
    hReTail hvb.le hSubB hFlatRight (by rw [hQfV,hQfB]; exact hReB.le)
  have hReUV' : (q u).re < (q v).re := by rw [hQfU,hQfV]; exact hReUV
  have hChAvoid (x : ℝ) (hx : x ∈ J) (hOff : x ∉ Icc u v) : e (q x) ∉ segment ℝ (e (q v)) (e (q u)) := by
    have hImage : e '' segment ℝ (q v) (q u) = segment ℝ (e (q v)) (e (q u)) :=
      image_segment ℝ e.toLinearEquiv.toLinearMap.toAffineMap (q v) (q u)
    rw [←hImage]
    rintro ⟨z,hz,he⟩
    have he' := e.injective he
    subst z
    rw [segment_eq_image_lineMap] at hz
    obtain ⟨s₀,⟨hs₀,hs₁⟩,heSeg⟩ := hz
    have he := congrArg Complex.re heSeg
    rw [AffineMap.lineMap_apply_module,Complex.add_re,Complex.real_smul,Complex.real_smul] at he
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at he
    have hGap := sub_nonneg.mpr hReUV'.le
    rcases not_and_or.mp hOff with h | h
    · have hLess : x < u := lt_of_not_ge h
      have hRe := hMonoA ⟨hx.1,hLess.le⟩ ⟨hau.le,le_rfl⟩ hLess
      nlinarith [mul_nonneg (sub_nonneg.mpr hs₁) hGap]
    · have hGreater : v < x := lt_of_not_ge h
      have hRe := hMonoB ⟨le_rfl,hvb.le⟩ ⟨hGreater.le,hx.2⟩ hGreater
      nlinarith [mul_nonneg hs₀ hGap]
  have hAmono : StrictMono A := fun i j hij => Nat.add_lt_add_left hij k
  let L' : Plane →L[ℝ] ℝ := L.comp e.symm.toContinuousLinearMap
  have hL' : Surjective L' := hL.comp e.symm.surjective
  have hLin (z : ℂ) : L' (e z)=L z := by
    change L (e.symm (e z))=L z
    rw [e.symm_apply_apply]
  obtain ⟨P,B,hSize,hPGP,hSlots,hArc,hCarrier⟩ :=
    exists_timed_polygon_arc_of_supporting_rail_with_tail_avoidance m n t ht A hAmono (by change k+(m+2) ≤ n+1; omega)
      q hq hQinj hQFine
      (fun i hi x hx => by
        have hJ : A i ≤ n := by dsimp [A]; omega
        have hSucc : A i+1 = A (i+1) := by simp [A,Nat.add_assoc]
        have hx' : x ∈ Icc (t (A i)) (t (A i+1)) := by rwa [hSucc]
        rw [hQFine (A i) hJ x hx',hSucc,AffineMap.lineMap_apply_module,AffineMap.lineMap_apply_module,
          map_add,map_smul,map_smul])
      L' hL' r
      (by change L' (e (q (t k)))=r; rw [hLin,hFoot₀,hUrail])
      (by change L' (e (q (t (k+(m+2)))))=r; rw [hLin,←Nat.add_assoc,hFoot₁,hVrail])
      (fun x hx => by
        rw [hLin]
        apply hSigns
        change x ∈ Ioo (t k) (t (k+(m+2))) at hx
        simpa only [Nat.add_assoc] using hx)
      (fun x hx hOut => by
        have hxJ : x ∈ J := by rwa [hA,hnB] at hx
        have hoff : x ∉ Icc u v := by
          change x ∉ Icc (t k) (t (k+(m+2))) at hOut
          rwa [hm',hT₀,hT₁] at hOut
        have hLevel : L' (e (q x)) = r := (hLin _).trans (hTail x hxJ (fun h => hoff (Ioo_subset_Icc_self h)))
        refine ⟨hLevel.le,?_⟩
        change e (q x) ∉ segment ℝ (e (q (t (k+(m+2))))) (e (q (t k)))
        rw [hm',hT₀,hT₁]
        exact hChAvoid x hxJ hoff)
      (fun i j l hi hj hl hij hjl hil => by
        rw [←map_sub,←map_sub,complexToPolygonPlane_det,hQZ _ (by dsimp [A]; omega),
          hQZ _ (by dsimp [A]; omega),hQZ _ (by dsimp [A]; omega)]
        exact hGP j i l hj hi hl hij.symm hil hjl)
  have hUcap : closure (inside P.polygon.carrier) ⊆ e '' D := by
    apply closed_polygon_region_subset_of_unbounded_exterior P.polygon _ _ hExterior.1 hExterior.2
    rw [hCarrier]
    apply union_subset
    · rintro _ ⟨x,hx,rfl⟩
      have hIn : x ∈ Icc c d₀ := by
        change x ∈ Icc (t k) (t (k+(m+2))) at hx
        rw [hm',hT₀,hT₁] at hx
        exact hF hx
      exact mem_image_of_mem e (hQInD hIn)
    have hl : q (t (A (m+2)))=f v := by
      change q (t (k+(m+2)))=f v
      simpa only [Nat.add_assoc] using hFoot₁
    have hr : q (t (A 0))=f u := by simpa only [A,Nat.add_zero] using hFoot₀
    rw [hl,hr]
    have hImage : e '' segment ℝ (f v) (f u) = segment ℝ (e (f v)) (e (f u)) :=
      image_segment ℝ e.toLinearEquiv.toLinearMap.toAffineMap (f v) (f u)
    exact hImage ▸ image_mono hRail
  refine ⟨k,t,d,P,B,hk,ht,hd,hA,hT₀,hT₁,hB,hSize,hSlots,hPGP,by rw [hArc]; exact hQIn,(by rw [hArc]; exact hQInD),hUcap,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    rw [hArc]
    exact (hQClose x hx).trans (by linarith [hδ₂])
  · rw [hArc,←hA,hQZ 0 (Nat.zero_le _),hFixed 0 (Or.inl (Nat.zero_le _))]
  · rw [hArc,←hnB,hQZ (n+1) le_rfl,hFixed (n+1) (Or.inr (by omega))]
  · rw [hArc,←hT₀,hFoot₀,hT₀]
  · rw [hArc,←hT₁,←hm,hFoot₁,hm,hT₁]
  · intro x hx hx'
    rw [hArc]
    exact hTail x hx hx'
  · exact fun i hi => ⟨(hGap i hi).1,((hGap i hi).2).trans_le (min_le_right _ _)⟩
  · intro ρ hρ hSmall i hi x hx hx'
    rw [hArc,hQZ _ (by omega),hQZ _ (by omega)]
    exact hVel t n ht hA hnB d ρ hd hρ hSmall (fun j hj => ⟨(hGap j (by omega)).1,((hGap j (by omega)).2).trans_le (min_le_left _ _)⟩) z
      (fun j hj => (hZ j hj).2) i (by omega) x hx hx'

/-- Prepare the exact flat-tail polygon in a single prescribed open sheet. -/
theorem exists_timed_polygon_arc_of_regular_return_with_level_tails
    (f : ℝ → ℂ) (hf : ContDiff ℝ 1 f) {a u v b η η₀ : ℝ}
    (hau : a < u) (huv : u < v) (hvb : v < b) (hη : 0 < η) (hη₀ : 0 < η₀)
    (hSimple : InjOn f (Icc a b)) (hReg : ∀ x ∈ Icc a b, deriv f x ≠ 0)
    (r : ℝ)
    (hLeft : ∀ x ∈ Icc a u, (f x).im = r) (hRight : ∀ x ∈ Icc v b, (f x).im = r)
    (hAbove : ∀ x ∈ Ioo u v, r < (f x).im)
    (hReA : (f a).re < (f u).re) (hReUV : (f u).re < (f v).re) (hReB : (f v).re < (f b).re)
    (U : Set ℂ) (hU : IsOpen U) (hIn : f '' Icc a b ⊆ U)
    (hRail : segment ℝ (f v) (f u) ⊆ U)
    (hExterior : IsPreconnected (complexToPolygonPlane '' U)ᶜ ∧
      ¬ Bornology.IsBounded (complexToPolygonPlane '' U)ᶜ) :
    ∃ (k : ℕ) (t : ℕ → ℝ) (d : ℝ) (P : PolygonWithBase)
      (B : TimedPolygonArc t (3*k-1) P), 2 < k ∧ StrictMono t ∧ 0 < d ∧
      t 0=a ∧ t k=u ∧ t (2*k)=v ∧ t (3*k)=b ∧
      P.size=k-2 ∧ B.slots=(fun j => k+j) ∧
      ClosedPolygon.AllTriplesNoncollinear P.polygon ∧
      MapsTo B.arc (Icc a b) U ∧ closure (inside P.polygon.carrier) ⊆ complexToPolygonPlane '' U ∧
      (∀ x ∈ Icc a b, ‖B.arc x-f x‖ ≤ η) ∧ B.arc a=f a ∧ B.arc b=f b ∧
      B.arc u=f u ∧ B.arc v=f v ∧
      (∀ x ∈ Icc a b, x ∉ Ioo u v → (B.arc x).im = r) ∧
      (∀ i < 3*k, d ≤ t (i+1)-t i) ∧
      ∀ ρ > (0 : ℝ), 8*ρ < d → ∀ i < 3*k, ∀ x ∈ Icc a b, x ∈ Icc (t i-ρ) (t (i+1)+ρ) →
        ‖(t (i+1)-t i)⁻¹ • (B.arc (t (i+1))-B.arc (t i))-deriv f x‖ ≤ η₀ := by
  obtain ⟨k,t,d,P,B,hk,ht,hd,hA,hT₀,hT₁,hB,hSize,hSlots,hGP,hQ,_,hPoly,hNear,hA₀,hB₀,hU₀,hV₀,hTail,hGap,hVel⟩ :=
    exists_timed_polygon_arc_of_regular_return_with_level_tails_and_nested_sheets f hf hau huv hvb hη hη₀ hSimple hReg r hLeft hRight hAbove hReA hReUV hReB
      U U hU hU hIn (σ := 1) zero_lt_one subset_rfl (Icc_subset_Icc hau.le hvb.le) hIn hRail hExterior
  exact ⟨k,t,d,P,B,hk,ht,hd,hA,hT₀,hT₁,hB,hSize,hSlots,hGP,hQ,hPoly,hNear,hA₀,hB₀,hU₀,hV₀,hTail,
    fun j hj => (hGap j hj).1,hVel⟩



end WP.Spectral.RelativeGeodesic

end

section

/-! A regular smooth rail escape track with the C1 control of the
literal initial polygon and stationary outer tails. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000

open Function Metric Set Schoenflies
open scoped ContDiff

namespace WP.Spectral.RelativeGeodesic

private theorem smooth_rail_escape_lineMap (p q : ℂ) (s : ℝ) :
    AffineMap.lineMap p q s = p+s • (q-p) := by
  rw [AffineMap.lineMap_apply_module]
  module

private theorem smooth_rail_escape_time_lineMap (p q : ℂ) (x a b : ℝ) :
    AffineMap.lineMap p q ((x-a)/(b-a)) = p+(x-a) • ((b-a)⁻¹ • (q-p)) := by
  rw [smooth_rail_escape_lineMap,smul_smul,div_eq_mul_inv]

/-- The actual timed ear geometry admits a joint smooth embedded
rounding of its strict escape. The initial derivative error is bounded
by the previously chosen literal vertex velocities. -/
theorem exists_smooth_timed_polygon_rail_escape_track
    (t : ℕ → ℝ) (ht : StrictMono t) (n : ℕ) (hn : 0 < n)
    (P : PolygonWithBase) (hGP : ClosedPolygon.AllTriplesNoncollinear P.polygon)
    (PArc : TimedPolygonArc t n P)
    (hFirst : 1 < PArc.slots 0) (hLast : PArc.slots (P.size+2) < n)
    {d η η₀ : ℝ} (hd : 0 < d) (hη : 0 < η) (hGap : ∀ i ≤ n, d ≤ t (i+1)-t i)
    (U : Set ℂ) (hU : IsOpen U) (L : ℂ →L[ℝ] ℝ) (u : ℂ) (hu : 0 < L u) (r : ℝ)
    (target : ℝ → ℂ) :
    let J := Icc (t 0) (t (n+1))
    let a := t (PArc.slots 0)
    let b := t (PArc.slots (P.size+2))
    MapsTo PArc.arc J U →
    closure (inside P.polygon.carrier) ⊆ complexToPolygonPlane '' U →
    L (PArc.arc a) = r → L (PArc.arc b) = r →
    (∀ x ∈ J, x ∉ Icc a b → L (PArc.arc x) < r) →
    (∀ ρ > (0 : ℝ), 8*ρ<d → ∀ i ≤ n, ∀ x ∈ J, x ∈ Icc (t i-ρ) (t (i+1)+ρ) →
      ‖(t (i+1)-t i)⁻¹ • (PArc.arc (t (i+1))-PArc.arc (t i))-target x‖ ≤ η₀) →
    ∃ ρ > (0 : ℝ), ∃ F : ℝ×ℝ → ℂ, 8*ρ<d ∧ ContDiff ℝ ∞ F ∧
      (∀ x ∈ J, ‖F (0,x)-PArc.arc x‖ ≤ η ∧ ‖deriv (fun y => F (0,y)) x-target x‖ ≤ η₀) ∧
      (∀ x ∈ J, L (F (1,x)) < r) ∧
      F (0,t 0)=PArc.arc (t 0) ∧ F (0,t (n+1))=PArc.arc (t (n+1)) ∧
      (∀ s : unitInterval, InjOn (fun x => F (s.val,x)) J ∧ MapsTo (fun x => F (s.val,x)) J U ∧
        ∀ x ∈ J, deriv (fun y => F (s.val,y)) x ≠ 0) ∧
      (∀ s x, x ≤ t 1-ρ → F (s,x)=F (0,x)) ∧
      ∀ s x, t n+ρ ≤ x → F (s,x)=F (0,x) := by
  let J := Icc (t 0) (t (n+1))
  let a := t (PArc.slots 0)
  let b := t (PArc.slots (P.size+2))
  dsimp only
  intro hArc hPolygon hA hB hBelow hVel
  have hEnd (j : ℕ) (hj : j ≤ n+1) : t j ∈ J :=
    ⟨ht.monotone (Nat.zero_le _),ht.monotone hj⟩
  obtain ⟨q,W,hSteps,hChord,hOff⟩ :=
    exists_timed_polygon_base_chord t ht n U P hGP PArc hArc hPolygon
  obtain ⟨hq,hqInj,hqIn,hqFine⟩ :=
    timed_polygon_base_chord_properties t ht n U P PArc q W hSteps hChord hOff
  have hWeak (x : ℝ) (hx : x ∈ J) : L (q x) ≤ r := by
    by_cases h : x ∈ Icc a b
    · rw [hChord x h,AffineMap.lineMap_apply_module,map_add,map_smul,map_smul,hA,hB]
      simp only [smul_eq_mul]
      linarith
    rw [hOff x (fun h' => h (Ioo_subset_Icc_self h'))]
    exact (hBelow x hx h).le
  let tail : Set ℕ := {0,1,n,n+1}
  have hTailOut (j : ℕ) (hj : j ∈ tail) : t j ∉ Icc a b := by
    change j=0 ∨ j=1 ∨ j=n ∨ j=n+1 at hj
    rcases hj with h | h | h | h
    · exact fun h' => (ht (by change j < PArc.slots 0; omega)).not_ge h'.1
    · exact fun h' => (ht (by change j < PArc.slots 0; omega)).not_ge h'.1
    · exact fun h' => (ht (by change PArc.slots (P.size+2) < j; omega)).not_ge h'.2
    · exact fun h' => (ht (by change PArc.slots (P.size+2) < j; omega)).not_ge h'.2
  have hTailRail (j : ℕ) (hj : j ≤ n+1) (hTail : j ∈ tail) : L (q (t j)) < r := by
    have hOut := hTailOut j hTail
    rw [hOff _ (fun h' => hOut (Ioo_subset_Icc_self h'))]
    exact hBelow _ (hEnd j hj) hOut
  obtain ⟨q',hq',hFixedTail,hq'Fine,hStrict,hEscape⟩ :=
    exists_stable_rail_escape_vertex_phase t ht n hn q hq hqInj hqFine U hU hqIn L u hu r
      hWeak tail hTailRail hd hη hGap
  let W' (i j : ℕ) := if i ≤ W.steps then W.arcs i (t j) else q' (t j)
  have hw (i : ℕ) (hi : i ≤ W.steps) (j : ℕ) : W' i j = W.arcs i (t j) := ite_eq_left hi
  have hw' (j : ℕ) : W' (W.steps+1) j = q' (t j) := ite_eq_right (by omega)
  have hTailW (j : ℕ) (hj : j ∈ tail) (i : ℕ) (hi : i ≤ W.steps+1) :
      W' i j = W' 0 j := by
    have hj' : j ≤ n+1 := by
      change j=0 ∨ j=1 ∨ j=n ∨ j=n+1 at hj
      rcases hj with h|h|h|h <;> omega
    have hSame : t j ∉ Ioo a b := fun h => hTailOut j hj (Ioo_subset_Icc_self h)
    rw [hw 0 (Nat.zero_le _) j,W.start]
    by_cases h : i ≤ W.steps
    · rw [hw i h j]
      exact W.fixed i h hSame
    have he : i = W.steps+1 := by omega
    rw [he,hw' j,hFixedTail j hj' hj]
    exact hOff _ hSame
  let S := {z : ℂ | L z < r}
  have hS : IsOpen S := isOpen_lt L.continuous continuous_const
  have hFinal : MapsTo q' J S := fun x hx => (hStrict x hx).1
  obtain ⟨ρ,hρ,F,hR,hF,hClose,hSimple,hEnd,hF0,hF1,hLeft,hRight⟩ :=
    exists_smooth_vertex_track_with_initial_velocity
      t ht n hn W' (W.steps+1) (by omega) hd hη hGap hTailW U S hU hS
      PArc.arc q' hq' hFinal target
      (fun j hj x hx => by
        dsimp only
        rw [hw 0 (Nat.zero_le _) j,hw 0 (Nat.zero_le _) (j+1),W.start,
          ←smooth_rail_escape_time_lineMap]
        exact PArc.fineCell j hj x hx)
      (fun j hj x hx => by
        dsimp only
        rw [hw' j,hw' (j+1),←smooth_rail_escape_time_lineMap]
        exact hq'Fine j hj x hx)
      (fun i hi s hs => by
        by_cases h : i < W.steps
        · obtain ⟨g,hg,hMap,hCell⟩ := W.safe i h s hs
          refine ⟨g,hg,hMap,?_⟩
          intro j hj x hx
          rw [hCell j hj x hx,smooth_rail_escape_time_lineMap,smooth_rail_escape_lineMap,smooth_rail_escape_lineMap]
          simp only [hw i h.le,hw (i+1) (Nat.succ_le_of_lt h)]
        have he : i = W.steps := by omega
        subst i
        let g (x : ℝ) := AffineMap.lineMap (q x) (q' x) s
        obtain ⟨hg,hMap,hCell⟩ := hEscape s hs
        refine ⟨g,hg,hMap,?_⟩
        intro j hj x hx
        have heq := hCell j hj x hx
        change g x = AffineMap.lineMap (g (t j)) (g (t (j+1))) _ at heq
        dsimp only
        change g x = _
        rw [heq,hw _ le_rfl,hw _ le_rfl,hw',hw',W.finish,smooth_rail_escape_time_lineMap]
        unfold g
        rw [smooth_rail_escape_lineMap,smooth_rail_escape_lineMap])
      (fun ρ hρ hR j hj x hx hx' => by
        rw [hw 0 (Nat.zero_le _) j,hw 0 (Nat.zero_le _) (j+1),W.start]
        exact hVel ρ hρ hR j hj x hx hx')
  exact ⟨ρ,hρ,F,hR,hF,hClose,fun x hx => hEnd hx,hF0,hF1,hSimple,hLeft,hRight⟩


/-- Round the actual finite ear track with its prescribed initial velocities
and its exact terminal level. -/
theorem exists_smooth_timed_polygon_terminal_level_track
    (t : ℕ → ℝ) (ht : StrictMono t) (n : ℕ) (hn : 0 < n)
    (P : PolygonWithBase) (hGP : ClosedPolygon.AllTriplesNoncollinear P.polygon)
    (PArc : TimedPolygonArc t n P)
    (hFirst : 1 < PArc.slots 0) (hLast : PArc.slots (P.size+2) < n)
    {d η η₀ : ℝ} (hd : 0 < d) (hη : 0 < η) (hGap : ∀ i ≤ n, d ≤ t (i+1)-t i)
    (U : Set ℂ) (hU : IsOpen U) (r : ℝ)
    (target : ℝ → ℂ) :
    let J := Icc (t 0) (t (n+1))
    let a := t (PArc.slots 0)
    let b := t (PArc.slots (P.size+2))
    MapsTo PArc.arc J U →
    closure (inside P.polygon.carrier) ⊆ complexToPolygonPlane '' U →
    (∀ x ∈ J, x ∉ Ioo a b → (PArc.arc x).im = r) →
    (∀ ρ > (0 : ℝ), 8*ρ<d → ∀ i ≤ n, ∀ x ∈ J, x ∈ Icc (t i-ρ) (t (i+1)+ρ) →
      ‖(t (i+1)-t i)⁻¹ • (PArc.arc (t (i+1))-PArc.arc (t i))-target x‖ ≤ η₀) →
    ∃ ρ > (0 : ℝ), ∃ F : ℝ×ℝ → ℂ, 8*ρ<d ∧ ContDiff ℝ ∞ F ∧
      (∀ x ∈ J, ‖F (0,x)-PArc.arc x‖ ≤ η ∧ ‖deriv (fun y => F (0,y)) x-target x‖ ≤ η₀) ∧
      (∀ x ∈ J, (F (1,x)).im = r) ∧
      F (0,t 0)=PArc.arc (t 0) ∧ F (0,t (n+1))=PArc.arc (t (n+1)) ∧
      (∀ s : unitInterval, InjOn (fun x => F (s.val,x)) J ∧ MapsTo (fun x => F (s.val,x)) J U ∧
        ∀ x ∈ J, deriv (fun y => F (s.val,y)) x ≠ 0) ∧
      (∀ s x, x ≤ t 1-ρ → F (s,x)=F (0,x)) ∧
      ∀ s x, t n+ρ ≤ x → F (s,x)=F (0,x) := by
  let J := Icc (t 0) (t (n+1))
  let a := t (PArc.slots 0)
  let b := t (PArc.slots (P.size+2))
  dsimp only
  intro hArc hPolygon hFlat hVel
  obtain ⟨q,W,hSteps,hChord,hOff⟩ :=
    exists_timed_polygon_base_chord t ht n U P hGP PArc hArc hPolygon
  obtain ⟨hq,_,hqIn,hqFine⟩ := timed_polygon_base_chord_properties t ht n U P PArc q W hSteps hChord hOff
  let L := Complex.imCLM
  have ha : a ∈ J := ⟨ht.monotone (Nat.zero_le _),ht.monotone
    ((PArc.strictSlots.monotone (show 0 ≤ P.size+2 by omega)).trans (hLast.le.trans (Nat.le_succ _)))⟩
  have hb : b ∈ J := ⟨ht.monotone (Nat.zero_le _),ht.monotone (hLast.le.trans (Nat.le_succ _))⟩
  have haLevel : L (PArc.arc a) = r := hFlat a ha (fun h => h.1.false)
  have hbLevel : L (PArc.arc b) = r := hFlat b hb (fun h => h.2.false)
  change L (PArc.arc (t (PArc.slots 0))) = r at haLevel
  change L (PArc.arc (t (PArc.slots (P.size+2)))) = r at hbLevel
  have hGoal (x : ℝ) (hx : x ∈ J) : L (q x) = r := by
    by_cases h : x ∈ Ioo a b
    · rw [hChord x (Ioo_subset_Icc_self h),AffineMap.lineMap_apply_module,map_add,map_smul,map_smul,haLevel,hbLevel]
      simp only [smul_eq_mul]
      ring
    · rw [hOff x h]
      exact hFlat x hx h
  let w (i j : ℕ) := W.arcs i (t j)
  have hTail (j : ℕ) (hj : j ∈ ({0,1,n,n+1} : Set ℕ)) (i : ℕ) (hi : i ≤ W.steps) : w i j = w 0 j := by
    have hJ : t j ∉ Ioo a b := by
      rcases hj with h | h | h | h
      · exact fun h' => h'.1.not_ge (ht.monotone (by rw [h]; omega))
      · exact fun h' => h'.1.not_ge (ht.monotone (h ▸ hFirst.le))
      · exact fun h' => h'.2.not_ge (ht.monotone (h.symm ▸ hLast.le))
      · exact fun h' => h'.2.not_ge (ht.monotone (by rw [h]; omega))
    change W.arcs i (t j) = W.arcs 0 (t j)
    rw [W.start]
    exact W.fixed i hi hJ
  have hQ (j : ℕ) (hj : j ≤ n+1) : t j ∈ J := ⟨ht.monotone (Nat.zero_le _),ht.monotone hj⟩
  obtain ⟨ρ,hρ,F,hSmall,hF,hNear,hSafe,_,hF0,hF1,hTailL,hTailR,hExact⟩ :=
    exists_smooth_vertex_track_with_initial_velocity_preserving_terminal_level
      t ht n hn w W.steps hSteps hd hη hGap hTail U U hU hU PArc.arc q hq hqIn target
      (fun j hj x hx => by
        have hCell := PArc.fineCell j hj x hx
        change PArc.arc x = W.arcs 0 (t j)+(x-t j) •
          ((t (j+1)-t j)⁻¹ • (W.arcs 0 (t (j+1))-W.arcs 0 (t j)))
        rw [W.start,←smooth_rail_escape_time_lineMap]
        exact hCell)
      (fun j hj x hx => by
        change q x = W.arcs W.steps (t j)+(x-t j) •
          ((t (j+1)-t j)⁻¹ • (W.arcs W.steps (t (j+1))-W.arcs W.steps (t j)))
        rw [W.finish,←smooth_rail_escape_time_lineMap]
        exact hqFine j hj x hx)
      (fun i hi s hs => by
        obtain ⟨g,hg,hMap,hCell⟩ := W.safe i hi s hs
        refine ⟨g,hg,hMap,?_⟩
        intro j hj x hx
        rw [hCell j hj x hx,smooth_rail_escape_time_lineMap,smooth_rail_escape_lineMap,smooth_rail_escape_lineMap])
      (fun ρ hp hSmall j hj x hx hx' => by simpa only [w,W.start] using hVel ρ hp hSmall j hj x hx hx')
  have hFinite (j : ℕ) (hj : j ≤ n+1) : L (w W.steps j) = r := by
    change L (W.arcs W.steps (t j)) = r
    rw [W.finish]
    exact hGoal _ (hQ j hj)
  exact ⟨ρ,hρ,F,hSmall,hF,hNear,hExact L.toLinearMap r hFinite,hF0,hF1,hSafe,hTailL,hTailR⟩


end WP.Spectral.RelativeGeodesic

end

section

/-! A regular original plane return supplies the same smooth strict
rail escape, with controlled initial C1 error and unchanged tail germs. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

open Function Set
open scoped ContDiff

namespace WP.Spectral.RelativeGeodesic

/-- From any original regular simple chart return with real exterior
time margins, produce one smooth embedded strict escape. Its initial
arc can be arbitrarily C1 close to the original and agrees at both
outer endpoints. The external tail germs are constant during the
entire motion. -/
theorem exists_smooth_rail_escape_track_of_regular_return
    (f : ℝ → ℂ) (hf : ContDiff ℝ 1 f) {a u v b η : ℝ}
    (hau : a < u) (huv : u < v) (hvb : v < b) (hη : 0 < η)
    (hSimple : InjOn f (Icc a b)) (hReg : ∀ x ∈ Icc a b, deriv f x ≠ 0)
    (L : ℂ →L[ℝ] ℝ) (hL : Surjective L) (r : ℝ)
    (hUrail : L (f u)=r) (hVrail : L (f v)=r)
    (hAbove : ∀ x ∈ Ioo u v, r < L (f x))
    (hBelow : ∀ x ∈ Icc a b, x ∉ Icc u v → L (f x) < r)
    (U : Set ℂ) (hU : IsOpen U) (hIn : f '' Icc a b ⊆ U)
    (hRail : segment ℝ (f v) (f u) ⊆ U)
    (hExterior : IsPreconnected (complexToPolygonPlane '' U)ᶜ ∧
      ¬ Bornology.IsBounded (complexToPolygonPlane '' U)ᶜ) :
    ∃ (a' b' : ℝ) (F : ℝ × ℝ → ℂ), a < a' ∧ b' < b ∧ ContDiff ℝ ∞ F ∧
      F (0,a)=f a ∧ F (0,b)=f b ∧
      (∀ x ∈ Icc a b, ‖F (0,x)-f x‖ ≤ η ∧ ‖deriv (fun y => F (0,y)) x-deriv f x‖ ≤ η) ∧
      (∀ x ∈ Icc a b, L (F (1,x)) < r) ∧
      (∀ s : unitInterval, InjOn (fun x => F (s.val,x)) (Icc a b) ∧
        MapsTo (fun x => F (s.val,x)) (Icc a b) U ∧
        ∀ x ∈ Icc a b, deriv (fun y => F (s.val,y)) x ≠ 0) ∧
      (∀ s x, x ≤ a' → F (s,x)=F (0,x)) ∧
      ∀ s x, b' ≤ x → F (s,x)=F (0,x) := by
  obtain ⟨k,t,d,P,A,hk,ht,hd,hA,hU₀,hV₀,hB,hSize,hSlots,hGP,hTrack,hPolygon,
    hClose,hCloseA,hCloseB,hFootU,hFootV,hOut,hGap,hVelocity⟩ :=
    exists_timed_polygon_arc_of_regular_return_with_margins f hf hau huv hvb (half_pos hη) hη
      hSimple hReg L hL r hUrail hVrail hAbove hBelow U hU hIn hRail hExterior
  let n := 3*k-1
  have hn : n+1=3*k := by dsimp [n]; omega
  have hnPos : 0<n := by omega
  have hT : t (n+1)=b := hn ▸ hB
  have hFirst : 1 < A.slots 0 := by rw [hSlots]; dsimp only; omega
  have hLast : A.slots (P.size+2) < n := by rw [hSlots,hSize]; dsimp only; omega
  have hC : t (A.slots 0) = u := by rw [hSlots]; simp [hU₀]
  have hD : t (A.slots (P.size+2)) = v := by
    rw [hSlots,hSize]
    change t (k+(k-2+2))=v
    rw [show k+(k-2+2)=2*k by omega,hV₀]
  obtain ⟨N,hN⟩ := hL 1
  have hN' : 0 < L N := hN ▸ zero_lt_one
  obtain ⟨ρ,hρ,F,hSmall,hF,hNear,hRailOut,hF0,hF1,hS,hLeft,hRight⟩ :=
    exists_smooth_timed_polygon_rail_escape_track t ht n hnPos P hGP A hFirst hLast
      hd (half_pos hη) (fun i hi => hGap i (by omega)) U hU L N hN' r (deriv f)
      (by simpa only [hA,hT] using hTrack)
      hPolygon (by rw [hC,hFootU,hUrail]) (by rw [hD,hFootV,hVrail])
      (by simpa only [hA,hT,hC,hD] using hOut)
      (fun ρ hρ hρD i hi x hx hx' => hVelocity ρ hρ hρD i (by omega) x
        (by simpa only [hA,hT] using hx) hx')
  have hLgap : (t 1-t 0) ≥ d := hGap 0 (by omega)
  have hRgap : (t (n+1)-t n) ≥ d := hGap n (by omega)
  refine ⟨t 1-ρ,t n+ρ,F,by linarith,by linarith,hF,
    (by rw [←hA,hF0,hA,hCloseA]),(by rw [←hT,hF1,hT,hCloseB]),?_ ,
    by simpa only [hA,hT] using hRailOut,
    by simpa only [hA,hT] using hS,hLeft,hRight⟩
  intro x hx
  have hx' : x ∈ Icc (t 0) (t (n+1)) := by simpa only [hA,hT] using hx
  have hδ := hNear x hx'
  exact ⟨(norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (by linarith [hδ.1,hClose x hx]),hδ.2⟩


/-- The original regular arc with two flat tails gives a safe C1-close
track ending at the exact original level. -/
theorem exists_smooth_terminal_level_track_of_regular_return
    (f : ℝ → ℂ) (hf : ContDiff ℝ 1 f) {a u v b η : ℝ}
    (hau : a < u) (huv : u < v) (hvb : v < b) (hη : 0 < η)
    (hSimple : InjOn f (Icc a b)) (hReg : ∀ x ∈ Icc a b, deriv f x ≠ 0)
    (r : ℝ)
    (hLeft : ∀ x ∈ Icc a u, (f x).im = r) (hRight : ∀ x ∈ Icc v b, (f x).im = r)
    (hAbove : ∀ x ∈ Ioo u v, r < (f x).im)
    (hReA : (f a).re < (f u).re) (hReUV : (f u).re < (f v).re) (hReB : (f v).re < (f b).re)
    (U : Set ℂ) (hU : IsOpen U) (hIn : f '' Icc a b ⊆ U)
    (hRail : segment ℝ (f v) (f u) ⊆ U)
    (hExterior : IsPreconnected (complexToPolygonPlane '' U)ᶜ ∧
      ¬ Bornology.IsBounded (complexToPolygonPlane '' U)ᶜ) :
    ∃ (a' b' : ℝ) (F : ℝ × ℝ → ℂ), a < a' ∧ b' < b ∧ ContDiff ℝ ∞ F ∧
      F (0,a)=f a ∧ F (0,b)=f b ∧
      (∀ x ∈ Icc a b, ‖F (0,x)-f x‖ ≤ η ∧ ‖deriv (fun y => F (0,y)) x-deriv f x‖ ≤ η) ∧
      (∀ x ∈ Icc a b, (F (1,x)).im = r) ∧
      (∀ s : unitInterval, InjOn (fun x => F (s.val,x)) (Icc a b) ∧
        MapsTo (fun x => F (s.val,x)) (Icc a b) U ∧
        ∀ x ∈ Icc a b, deriv (fun y => F (s.val,y)) x ≠ 0) ∧
      (∀ s x, x ≤ a' → F (s,x)=F (0,x)) ∧
      ∀ s x, b' ≤ x → F (s,x)=F (0,x) := by
  obtain ⟨k,t,d,P,A,hk,ht,hd,hA,hU₀,hV₀,hB,hSize,hSlots,hGP,hTrack,hPolygon,
    hClose,hCloseA,hCloseB,hFootU,hFootV,hOut,hGap,hVelocity⟩ :=
    exists_timed_polygon_arc_of_regular_return_with_level_tails f hf hau huv hvb (half_pos hη) hη
      hSimple hReg r hLeft hRight hAbove hReA hReUV hReB U hU hIn hRail hExterior
  let n := 3*k-1
  have hn : n+1=3*k := by dsimp [n]; omega
  have hnPos : 0<n := by omega
  have hT : t (n+1)=b := hn ▸ hB
  have hFirst : 1 < A.slots 0 := by rw [hSlots]; dsimp only; omega
  have hLast : A.slots (P.size+2) < n := by rw [hSlots,hSize]; dsimp only; omega
  have hC : t (A.slots 0) = u := by rw [hSlots]; simp [hU₀]
  have hD : t (A.slots (P.size+2)) = v := by
    rw [hSlots,hSize]
    change t (k+(k-2+2))=v
    rw [show k+(k-2+2)=2*k by omega,hV₀]
  obtain ⟨ρ,hρ,F,hSmall,hF,hNear,hRailOut,hF0,hF1,hS,hLeft,hRight⟩ :=
    exists_smooth_timed_polygon_terminal_level_track t ht n hnPos P hGP A hFirst hLast
      hd (half_pos hη) (fun i hi => hGap i (by omega)) U hU r (deriv f)
      (by simpa only [hA,hT] using hTrack)
      hPolygon
      (by simpa only [hA,hT,hC,hD] using hOut)
      (fun ρ hρ hρD i hi x hx hx' => hVelocity ρ hρ hρD i (by omega) x
        (by simpa only [hA,hT] using hx) hx')
  have hLgap : (t 1-t 0) ≥ d := hGap 0 (by omega)
  have hRgap : (t (n+1)-t n) ≥ d := hGap n (by omega)
  refine ⟨t 1-ρ,t n+ρ,F,by linarith,by linarith,hF,
    (by rw [←hA,hF0,hA,hCloseA]),(by rw [←hT,hF1,hT,hCloseB]),?_ ,
    by simpa only [hA,hT] using hRailOut,
    by simpa only [hA,hT] using hS,hLeft,hRight⟩
  intro x hx
  have hx' : x ∈ Icc (t 0) (t (n+1)) := by simpa only [hA,hT] using hx
  have hδ := hNear x hx'
  exact ⟨(norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (by linarith [hδ.1,hClose x hx]),hδ.2⟩


end WP.Spectral.RelativeGeodesic

end
