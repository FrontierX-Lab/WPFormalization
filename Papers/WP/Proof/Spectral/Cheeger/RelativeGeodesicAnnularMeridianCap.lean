import Mathlib.Order.Preorder.Finite
import Papers.WP.Proof.External.ArbitraryQuotientEssentialAnnulus
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Papers.WP.Proof.Topology.PlanarCrosscutClosedCells

/-! The component of a meridian in a closed annular carrier has actual
frontier endpoints and its entire open interval lies in the carrier's interior. -/

noncomputable section
set_option autoImplicit false

open Set Topology

namespace WP.Topology

/-- Find the maximal contiguous interior stretch surrounding a given
point of a proper meridian. The two available exterior points suffice. -/
theorem exists_meridian_interior_component
    {X : Type*} [TopologicalSpace X] (K : Set X) (hK : IsClosed K)
    (ray : ℝ → X) (hRay : Continuous ray) (r : ℝ) (hr : ray r∈interior K)
    (hLeft : ∃ x≤r, ray x∉K) (hRight : ∃ y≥r, ray y∉K) :
    ∃ a b : ℝ, a<r ∧ r<b ∧ ray a∈frontier K ∧ ray b∈frontier K ∧
      MapsTo ray (Ioo a b) (interior K) ∧ MapsTo ray (Icc a b) K := by
  let B := ray ⁻¹' (interior K)ᶜ
  let D := B ∩ Iic r
  let E := B ∩ Ici r
  have hB : IsClosed B := isOpen_interior.isClosed_compl.preimage hRay
  have hDne : D.Nonempty := by
    obtain ⟨x,hx,hxK⟩ := hLeft
    exact ⟨x,fun h => hxK (interior_subset h),hx⟩
  have hEne : E.Nonempty := by
    obtain ⟨y,hy,hyK⟩ := hRight
    exact ⟨y,fun h => hyK (interior_subset h),hy⟩
  have hDbd : BddAbove D := ⟨r,fun _ hx => hx.2⟩
  have hEbd : BddBelow E := ⟨r,fun _ hy => hy.2⟩
  let a := sSup D
  let b := sInf E
  have ha : a∈D := (hB.inter isClosed_Iic).csSup_mem hDne hDbd
  have hb : b∈E := (hB.inter isClosed_Ici).csInf_mem hEne hEbd
  have har : a<r := lt_of_le_of_ne ha.2 (fun he => ha.1 (he.symm ▸ hr))
  have hrb : r<b := lt_of_le_of_ne hb.2 (fun he => hb.1 (he ▸ hr))
  have hInside : MapsTo ray (Ioo a b) (interior K) := by
    intro x hx
    by_contra hout
    rcases le_total x r with h | h
    · exact hx.1.not_ge (le_csSup hDbd ⟨hout,h⟩)
    · exact hx.2.not_ge (csInf_le hEbd ⟨hout,h⟩)
  have hFull : MapsTo ray (Icc a b) K := by
    apply (closure_Ioo (har.trans hrb).ne).symm.subset.trans
    have hSub : Ioo a b ⊆ ray ⁻¹' K := by
      intro x hx
      change ray x ∈ K
      exact interior_subset (hInside hx)
    exact closure_minimal hSub (hK.preimage hRay)
  have hFace (x : ℝ) (hx : x∈Icc a b) (hOut : x∈B) : ray x∈frontier K :=
    ⟨subset_closure (hFull hx),hOut⟩
  have hab := (har.trans hrb).le
  exact ⟨a,b,har,hrb,hFace a ⟨le_rfl,hab⟩ ha.1,hFace b ⟨hab,le_rfl⟩ hb.1,hInside,hFull⟩

end WP.Topology

/-! Select a return along the meridian whose open branch lies inside
the compact carrier and which stays above an earlier old boundary hit. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Set Topology

namespace WP.Topology

/-- If the uppermost true contact crosses the smooth boundary, the next
interior meridian component ends there. An earlier true contact rules
out meeting the reference circle on this component's other end. -/
theorem exists_actual_annular_meridian_branch
    {X : Type*} [TopologicalSpace X] (K : Set X) (hK : IsClosed K)
    (ray : ℝ → X) (hRay : Continuous ray) {u b : ℝ} (hub : u<b)
    (hu : ray u∈frontier K) (hb : ray b∈frontier K)
    (hAbove : ∀ t>b, ray t∉frontier K)
    (hEscape : (∃ q≤u, ray q∉K) ∧ (∃ q>b, ray q∉K))
    (hCross : ∃ ε>0, MapsTo ray (Ioo (b-ε) b) (interior K) ∨
      MapsTo ray (Ioo b (b+ε)) (interior K)) :
    ∃ a∈Ico u b, ray a∈frontier K ∧
      MapsTo ray (Ioo a b) (interior K) ∧ MapsTo ray (Icc a b) K := by
  obtain ⟨hi,hj⟩ := hEscape
  obtain ⟨q,hqb,hqK⟩ := hj
  let S := ray '' Ioi b
  have hSCover : S⊆interior K ∪ Kᶜ := by
    rintro _ ⟨t,ht,rfl⟩
    by_cases h : ray t∈K
    · refine Or.inl ?_
      by_contra hn
      exact hAbove t ht ⟨subset_closure h,hn⟩
    · exact Or.inr h
  have hOutside : S⊆Kᶜ := by
    apply ((isPreconnected_Ioi.image _ hRay.continuousOn).subset_or_subset isOpen_interior
      hK.isOpen_compl ((disjoint_compl_right : Disjoint K Kᶜ).mono_left interior_subset) hSCover).resolve_left
    intro hs
    exact hqK (interior_subset (hs (mem_image_of_mem _ hqb)))
  obtain ⟨ε,hε,hflip⟩ := hCross
  have hBelow : MapsTo ray (Ioo (b-ε) b) (interior K) := by
    apply hflip.resolve_right
    intro h
    have hx : b+ε/2∈Ioo b (b+ε) := ⟨by linarith,by linarith⟩
    exact hOutside (mem_image_of_mem _ hx.1) (interior_subset (h hx))
  let r := (max u (b-ε)+b)/2
  have hMax : max u (b-ε)<b := max_lt hub (by linarith)
  have hur : u<r := by dsimp [r]; linarith [le_max_left u (b-ε)]
  have hrb : r<b := by dsimp [r]; linarith
  have hr : r∈Ioo (b-ε) b := ⟨by dsimp [r]; linarith [le_max_right u (b-ε)],hrb⟩
  have hL : ∃ q≤r, ray q∉K := by
    obtain ⟨p,hp,hpK⟩ := hi
    exact ⟨p,hp.trans hur.le,hpK⟩
  have hR : ∃ q≥r, ray q∉K := ⟨q,(hrb.trans hqb).le,hqK⟩
  obtain ⟨a,c,har,hrc,ha,hc,hI,hC⟩ := exists_meridian_interior_component K hK ray hRay
    r (hBelow hr) hL hR
  have hEq : c=b := by
    rcases lt_trichotomy c b with h|h|h
    · exact (hc.2 (hBelow ⟨hr.1.trans hrc,h⟩)).elim
    · exact h
    · exact (hb.2 (hI ⟨har.trans hrb,h⟩)).elim
  subst c
  have hua : u≤a := by
    by_contra! h
    exact hu.2 (hI ⟨h,hub⟩)
  exact ⟨a,⟨hua,har.trans hrb⟩,ha,hI,hC⟩

end WP.Topology

/-! A crosscut of the outer member of an annulus bounds a cap on the
side that avoids the entire inner compact region. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Function Set Schoenflies WP.Topology.PlanarCrosscutClosedCells

namespace WP.Spectral.RelativeGeodesic

/-- Choose one of the two actual arcs of the original outer curve and
retain its whole closed Jordan region inside the outer disk and apart
from the designated connected inner carrier. -/
theorem exists_annular_crosscut_cap
    {C P A B inner : Set Plane} {p q : Plane}
    (h : IsCrosscut C P p q) (hcut : IsCutPair C p q A B)
    (hInner : IsPreconnected inner) (hInside : inner ⊆ inside C \ P) :
    ∃ Q : Set Plane, (Q=A ∨ Q=B) ∧ IsJordanCurve (Q ∪ P) ∧
      closedRegion (Q ∪ P) ⊆ closedRegion C \ inner := by
  let hj : ∀ S : Set Plane, IsJordanCurve S → IsSeparating S := fun _ hS => jordan_curve_theorem hS
  have hSides : inner ⊆ inside (A ∪ P) ∪ inside (B ∪ P) := by
    rw [←h.inside_diff_eq hj hcut h.hasArcCollars]
    exact hInside
  have hA : IsOpen (inside (A ∪ P)) := (hj _ (h.isJordanCurve_union hcut)).isOpen_inside
  have hB : IsOpen (inside (B ∪ P)) := (hj _ (h.isJordanCurve_union hcut.symm)).isOpen_inside
  have hD := h.disjoint_sides hj hcut
  have hPart := closed_partition h hcut
  have hCap {U V : Set Plane} (hc : IsCutPair C p q U V)
      (hSubset : closedRegion (V ∪ P) ⊆ closedRegion C)
      (hIn : inner ⊆ inside (U ∪ P)) : closedRegion (V ∪ P) ⊆ closedRegion C \ inner := by
    intro z hz
    refine ⟨hSubset hz,?_⟩
    intro hi
    have hSide : z∈inside (U ∪ P) := hIn hi
    rw [side_eq_diff_closed_other h hc.symm] at hSide
    exact hSide.2 hz
  rcases hInner.subset_or_subset hA hB hD hSides with hIA | hIB
  · refine ⟨B,Or.inr rfl,?_,?_⟩
    · exact h.isJordanCurve_union hcut.symm
    · exact hCap hcut (hPart.symm ▸ subset_union_right) hIA
  · refine ⟨A,Or.inl rfl,?_,?_⟩
    · exact h.isJordanCurve_union hcut
    · exact hCap hcut.symm (hPart.symm ▸ subset_union_left) hIB

end WP.Spectral.RelativeGeodesic

/-! Form the exact polygonal crosscut from a rendered physical meridian
and choose the closed cap wholly inside the actual annular shell. -/

noncomputable section
set_option autoImplicit false

open Function Set Schoenflies WP.Topology.PlanarCrosscutClosedCells

namespace WP.Spectral.RelativeGeodesic

/-- The genuine rendered meridian interval and the selected original
outer arc bound a compact cap avoiding the entire inner carrier. -/
theorem exists_cap_of_rendered_annular_meridian
    (C inner : Set Plane) (hJordan : IsJordanCurve C) (hInner : IsPreconnected inner)
    (q : ℝ → Plane) {a b : ℝ} (hab : a<b) (hInj : InjOn q (Icc a b))
    (hA : q a∈C) (hB : q b∈C) (hInside : MapsTo q (Ioo a b) (inside C))
    (hSegment : q '' Icc a b = segment ℝ (q a) (q b))
    (hInnerAvoid : inner⊆inside C \ (q '' Icc a b)) :
    ∃ A : Set Plane, IsArcBetween A (q a) (q b) ∧ A⊆C ∧
      IsJordanCurve (A ∪ (q '' Icc a b)) ∧
      closedRegion (A ∪ (q '' Icc a b)) ⊆ closedRegion C \ inner := by
  have hEnds : q a ≠ q b := fun he => hab.ne (hInj ⟨le_rfl,hab.le⟩ ⟨hab.le,le_rfl⟩ he)
  let P := q '' Icc a b
  have hCut : IsCrosscut C P (q a) (q b) := by
    have hPSeg : P = segment ℝ (q a) (q b) := hSegment
    have hArc : IsArcBetween P (q a) (q b) := by rw [hPSeg]; exact isArcBetween_segment hEnds
    have hPoly : IsPolygonal P := by rw [hPSeg]; exact isPolygonal_segment (q a) (q b)
    refine ⟨hJordan, hArc, hPoly, hA, hB, ?_⟩
    rintro y ⟨⟨s,hs,rfl⟩,hy⟩
    have ha : a<s := lt_of_le_of_ne hs.1 (by
      intro he
      subst s
      exact hy (Or.inl rfl))
    have hb : s<b := lt_of_le_of_ne hs.2 (by
      intro he
      subst s
      exact hy (Or.inr rfl))
    exact hInside ⟨ha,hb⟩
  obtain ⟨U,V,hPair⟩ := exists_isCutPair hJordan hA hB hEnds
  obtain ⟨A,hSide,hJ,hSub⟩ := exists_annular_crosscut_cap hCut hPair hInner hInnerAvoid
  rcases hSide with h | h
  · subst A
    exact ⟨U, hPair.fst, hPair.fst_subset, hJ, hSub⟩
  · subst A
    exact ⟨V, hPair.snd, hPair.snd_subset, hJ, hSub⟩

end WP.Spectral.RelativeGeodesic

noncomputable section
open Function Set Schoenflies WP.Topology.PlanarCrosscutClosedCells

namespace WP.Spectral.RelativeGeodesic

private theorem closedRegion_eq_compl_outside (C : Set Plane) :
    closedRegion C = (outside C)ᶜ := by
  ext x
  constructor
  · rintro (hx | hx)
    · exact fun hOut => outside_subset_compl hOut hx
    · exact fun hOut => disjoint_left.mp disjoint_inside_outside hx hOut
  · intro hx
    by_cases h : x ∈ C
    · exact Or.inl h
    · have hp : x ∈ inside C ∪ outside C := by rw [inside_union_outside]; exact h
      exact Or.inr (hp.resolve_right hx)

private theorem interior_closedRegion_eq_inside (C : Set Plane) (hC : IsJordanCurve C) :
    interior (closedRegion C) = inside C := by
  let h := jordan_curve_theorem hC
  refine Subset.antisymm ?_ (interior_maximal subset_union_right h.isOpen_inside)
  intro x hx
  rcases interior_subset hx with hFront | hInside
  · have hOut : x ∈ closure (outside C) := frontier_subset_closure (h.frontier_outside.symm ▸ hFront)
    have hNot : x ∉ closure (outside C) := by
      change x ∈ (closure (outside C))ᶜ
      rw [← interior_compl, ← closedRegion_eq_compl_outside C]
      exact hx
    contradiction
  · exact hInside

/-- Two transverse outer contacts select a genuine physical meridian branch.
Its open interval lies inside the outer Jordan disk and its closed interval avoids the inner disk. -/
theorem exists_rendered_meridian_crosscut_branch
    (C inner : Set Plane) (hC : IsJordanCurve C) (hInnerClosed : IsClosed inner)
    (q : ℝ → Plane) (hq : Continuous q)
    {u b : ℝ} (hub : u < b)
    (hu : q u ∈ C) (hb : q b ∈ C)
    (hAvoid : ∀ t ≥ u, q t ∉ inner)
    (hAbove : ∀ t > b, q t ∉ frontier (closedRegion C \ interior inner))
    (hEscape : (∃ w ≤ u, q w ∉ closedRegion C \ interior inner) ∧
      (∃ w > b, q w ∉ closedRegion C \ interior inner))
    (hCross : ∃ ε > 0, MapsTo q (Ioo (b - ε) b) (interior (closedRegion C \ interior inner)) ∨
      MapsTo q (Ioo b (b + ε)) (interior (closedRegion C \ interior inner))) :
    ∃ a ∈ Ico u b, q a ∈ C ∧ MapsTo q (Ioo a b) (inside C) ∧
      Disjoint (q '' Icc a b) inner := by
  let K := closedRegion C \ interior inner
  have hOuterClosed : IsClosed (closedRegion C) := by
    rw [closedRegion_eq_compl_outside C]
    exact (jordan_curve_theorem hC).isOpen_outside.isClosed_compl
  have hK : IsClosed K := hOuterClosed.sdiff isOpen_interior
  have hInt : interior K ⊆ inside C :=
    (interior_mono sdiff_subset).trans (interior_closedRegion_eq_inside C hC).subset
  have hContact (t : ℝ) (ht : t ≥ u) (h : q t ∈ C) : q t ∈ frontier K :=
    ⟨subset_closure ⟨Or.inl h, fun hi => hAvoid t ht (interior_subset hi)⟩,
      fun hi => inside_subset_compl (hInt hi) h⟩
  obtain ⟨a, ha, haFront, haInside, _⟩ := WP.Topology.exists_actual_annular_meridian_branch K hK q hq
    hub (hContact u le_rfl hu) (hContact b hub.le hb) hAbove hEscape hCross
  have haC : q a ∈ C := by
    rcases (hK.frontier_subset haFront).1 with h | hi
    · exact h
    · have hO : IsOpen (inside C \ inner) := (jordan_curve_theorem hC).isOpen_inside.sdiff hInnerClosed
      have hOK : inside C \ inner ⊆ K := fun _ hx => ⟨Or.inr hx.1, fun hin => hx.2 (interior_subset hin)⟩
      exact (haFront.2 (interior_maximal hOK hO ⟨hi, hAvoid a ha.1⟩)).elim
  refine ⟨a, ha, haC, fun _ ht => hInt (haInside ht), disjoint_left.mpr ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact hAvoid t (ha.1.trans ht.1)

/-- Two transverse contacts of a rendered physical meridian with the
outer contour select a compact meridian cap in the annular carrier.
The new branch joins original outer boundary points and avoids the
entire inner compact carrier. -/
theorem exists_rendered_cap_of_annular_meridian_return
    (C inner : Set Plane) (hC : IsJordanCurve C) (hInnerClosed : IsClosed inner)
    (hInnerConn : IsPreconnected inner) (hNest : inner ⊆ inside C)
    (q : ℝ → Plane) (hq : Continuous q) (hInj : Injective q)
    (hSegment : ∀ a b : ℝ, a ≤ b → q '' Icc a b = segment ℝ (q a) (q b))
    {u b : ℝ} (hub : u < b)
    (hu : q u ∈ C) (hb : q b ∈ C)
    (hAvoid : ∀ t ≥ u, q t ∉ inner)
    (hAbove : ∀ t > b, q t ∉ frontier (closedRegion C \ interior inner))
    (hEscape : (∃ w ≤ u, q w ∉ closedRegion C \ interior inner) ∧
      (∃ w > b, q w ∉ closedRegion C \ interior inner))
    (hCross : ∃ ε > 0, MapsTo q (Ioo (b - ε) b) (interior (closedRegion C \ interior inner)) ∨
      MapsTo q (Ioo b (b + ε)) (interior (closedRegion C \ interior inner))) :
    ∃ a ∈ Ico u b, ∃ A : Set Plane,
      IsArcBetween A (q a) (q b) ∧ A ⊆ C ∧
      IsJordanCurve (A ∪ (q '' Icc a b)) ∧ closedRegion (A ∪ (q '' Icc a b)) ⊆ closedRegion C \ inner := by
  obtain ⟨a, ha, haC, haInside, hApart⟩ := exists_rendered_meridian_crosscut_branch
    C inner hC hInnerClosed q hq hub hu hb hAvoid hAbove hEscape hCross
  have hIA : inner ⊆ inside C \ (q '' Icc a b) :=
    fun x hx => ⟨hNest hx, fun h => disjoint_left.mp hApart h hx⟩
  obtain ⟨A, hArc, hAC, hJ, hSub⟩ := exists_cap_of_rendered_annular_meridian C inner hC hInnerConn
    q ha.2 hInj.injOn haC hb haInside (hSegment a b ha.2.le) hIA
  exact ⟨a, ha, A, hArc, hAC, hJ, hSub⟩

end WP.Spectral.RelativeGeodesic

/-! Choose the actual original same-class boundary closest to a rendered
reference level in the cyclic chart. Its compact annular carrier excludes
every other member of the protected parallel family. -/

noncomputable section
set_option autoImplicit false

open Set Schoenflies

namespace WP.Spectral.RelativeGeodesic

/-- A remaining finite collection of disjoint cyclic contours which
separate the puncture has a smallest actual Jordan disk. -/
theorem exists_innermost_parallel_cyclic_contour
    {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (C : ι → Set Plane) (p : Plane)
    (hJordan : ∀ i, IsJordanCurve (C i)) (hPoint : ∀ i, p ∈ inside (C i))
    (hDisj : Pairwise (fun i j => Disjoint (C i) (C j))) :
    ∃ i ∈ s, ∀ j ∈ s, j ≠ i → C i ∪ inside (C i) ⊆ inside (C j) := by
  classical
  have hOrd {i j : ι} (hij : i ≠ j) :
      C i ∪ inside (C i) ⊆ inside (C j) ∨ C j ∪ inside (C j) ⊆ inside (C i) :=
    WP.Topology.ActualEssentialAnnulus.jordan_disks_nested_of_common_inside
      (jordan_curve_theorem (hJordan i)) (jordan_curve_theorem (hJordan j))
      (hDisj hij) (hPoint i) (hPoint j)
  revert hs
  induction s using Finset.induction_on with
  | empty =>
    intro h
    exact False.elim (Finset.not_nonempty_empty h)
  | @insert a s ha ih =>
    intro _
    by_cases h : s.Nonempty
    · obtain ⟨i,hi,hLeast⟩ := ih h
      have hai : a ≠ i := fun he => ha (he.symm ▸ hi)
      rcases hOrd hai with hA | hI
      · refine ⟨a,Finset.mem_insert_self _ _,?_⟩
        intro j hj hja
        have hjs := (Finset.mem_insert.mp hj).resolve_left hja
        by_cases hji : j = i
        · exact hji.symm ▸ hA
        · exact hA.trans (subset_union_right.trans (hLeast j hjs hji))
      · refine ⟨i,Finset.mem_insert_of_mem hi,?_⟩
        intro j hj hji
        rcases Finset.mem_insert.mp hj with rfl | hjs
        · exact hI
        · exact hLeast j hjs hji
    · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
      subst s
      refine ⟨a,Finset.mem_insert_self _ _,?_⟩
      intro j hj hja
      exact False.elim (hja (by simpa using hj))

/-- Close to the reference, the genuine compact annulus can be taken
without touching any other original contour of the same parallel family. -/
theorem exists_parallel_cyclic_carrier_avoiding_other_contours
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (hs : s.Nonempty) (C : ι → Set Plane) (R : Set Plane) (p : Plane)
    (hJordan : ∀ i, IsJordanCurve (C i)) (hPoint : ∀ i, p ∈ inside (C i))
    (hDisj : Pairwise (fun i j => Disjoint (C i) (C j)))
    (hR : ∀ i ∈ s, R ∪ inside R ⊆ inside (C i)) :
    ∃ i ∈ s, R ∪ inside R ⊆ inside (C i) ∧
      ∀ j ∈ s, j ≠ i → Disjoint ((C i ∪ inside (C i)) \ inside R) (C j) := by
  obtain ⟨i,hi,hNear⟩ := exists_innermost_parallel_cyclic_contour s hs C p hJordan hPoint hDisj
  refine ⟨i,hi,hR i hi,?_⟩
  intro j hj hji
  exact disjoint_left.mpr fun _ hx hy => inside_subset_compl (hNear j hj hji hx.1) hy

/-- A finite family of literal cyclic contours disjoint from a given
reference has a member next to the reference on either available side.
Its annular shell avoids every other original same-class contour. -/
theorem exists_adjacent_cyclic_contour_avoiding_the_finite_family
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (hs : s.Nonempty) (C : ι → Set Plane) (R : Set Plane) (p : Plane)
    (hJordan : ∀ i, IsJordanCurve (C i)) (hRefJordan : IsJordanCurve R)
    (hPoint : ∀ i, p ∈ inside (C i)) (hRefPoint : p ∈ inside R)
    (hDisj : Pairwise (fun i j => Disjoint (C i) (C j)))
    (hRefDisj : ∀ i, Disjoint R (C i)) :
    ∃ i ∈ s,
      (R ∪ inside R ⊆ inside (C i) ∧
        Disjoint ((C i ∪ inside (C i)) \ inside R) (⋃ j ∈ s.erase i, C j)) ∨
      (C i ∪ inside (C i) ⊆ inside R ∧
        Disjoint ((R ∪ inside R) \ inside (C i)) (⋃ j ∈ s.erase i, C j)) := by
  classical
  let D (i : ι) := C i ∪ inside (C i)
  let E := R ∪ inside R
  let outer := s.filter fun i => E ⊆ inside (C i)
  have hOrder (i : ι) : E ⊆ inside (C i) ∨ D i ⊆ inside R :=
    WP.Topology.ActualEssentialAnnulus.jordan_disks_nested_of_common_inside
      (jordan_curve_theorem hRefJordan) (jordan_curve_theorem (hJordan i))
      (hRefDisj i) hRefPoint (hPoint i)
  by_cases hOuter : outer.Nonempty
  · obtain ⟨i, hi, hiR, hAvoid⟩ := exists_parallel_cyclic_carrier_avoiding_other_contours
      outer hOuter C R p hJordan hPoint hDisj (fun j hj => (Finset.mem_filter.mp hj).2)
    refine ⟨i, (Finset.mem_filter.mp hi).1, Or.inl ⟨hiR, ?_⟩⟩
    rw [disjoint_iUnion_right]
    intro j
    rw [disjoint_iUnion_right]
    intro hj
    obtain ⟨hji, hjS⟩ := Finset.mem_erase.mp hj
    by_cases hjOuter : j ∈ outer
    · exact hAvoid j hjOuter hji
    · have hjR : D j ⊆ inside R := (hOrder j).resolve_left fun h =>
        hjOuter (Finset.mem_filter.mpr ⟨hjS, h⟩)
      exact disjoint_left.mpr fun _ ha hCj => ha.2 (hjR (Or.inl hCj))
  · have hInside (i : ι) (hi : i ∈ s) : D i ⊆ inside R := (hOrder i).resolve_left fun h =>
      hOuter ⟨i, Finset.mem_filter.mpr ⟨hi, h⟩⟩
    obtain ⟨i, hi⟩ := s.exists_maximalFor D hs
    refine ⟨i, hi.1, Or.inr ⟨hInside i hi.1, ?_⟩⟩
    rw [disjoint_iUnion_right]
    intro j
    rw [disjoint_iUnion_right]
    intro hj
    obtain ⟨hji, hjS⟩ := Finset.mem_erase.mp hj
    have hNear : D j ⊆ inside (C i) := by
      rcases WP.Topology.ActualEssentialAnnulus.jordan_disks_nested_of_common_inside
        (jordan_curve_theorem (hJordan j)) (jordan_curve_theorem (hJordan i))
        (hDisj hji) (hPoint j) (hPoint i) with hjI | hiJ
      · exact hjI
      · have hBack : D j ⊆ D i := hi.2 hjS (hiJ.trans subset_union_right)
        have hCj : (C j).Nonempty := (hJordan j).nonempty
        obtain ⟨x, hx⟩ := hCj
        exact (inside_subset_compl (hiJ (hBack (Or.inl hx))) hx).elim
    exact disjoint_left.mpr fun _ ha hCj => ha.2 (hNear (Or.inl hCj))

end WP.Spectral.RelativeGeodesic
