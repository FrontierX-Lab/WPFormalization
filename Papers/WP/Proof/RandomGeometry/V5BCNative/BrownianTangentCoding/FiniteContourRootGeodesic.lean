import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.FiniteContourProjectionInward
import Papers.WP.Proof.RandomGeometry.V5BCNative.IntermediateGoodWindows

/-! Geodesic segments in the actual finite contour sphere. Exact distance
splits give compatible finite samples on the segment. Compactness gives a
single isometric parametrization through all its times. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open Set Metric

namespace WP.V5.Brownian.TangentCoding

/-- Exact metric splits in a proper space give a geodesic on the original
distance interval. The finite constraints all lie in one compact ball. -/
theorem proper_geodesic_of_exact_radial_split {X : Type} [MetricSpace X] [ProperSpace X]
    (hSplit : ∀ x y : X, ∀ a : ℝ, 0 ≤ a → a ≤ dist x y →
      ∃ v : X, dist x v ≤ a ∧ dist v y ≤ dist x y-a) (x y : X) :
    ∃ f : Icc (0 : ℝ) (dist x y) → X, Isometry f ∧
      f ⟨0,le_rfl,dist_nonneg⟩ = x ∧ f ⟨dist x y,dist_nonneg,le_rfl⟩ = y := by
  classical
  let d := dist x y
  let I := Icc (0 : ℝ) d
  let o : I := ⟨0,le_rfl,dist_nonneg⟩
  let e : I := ⟨d,dist_nonneg,le_rfl⟩
  let D : Set (I → X) := {f | ∀ i, f i ∈ closedBall x d}
  have hD : IsCompact D := isCompact_pi_infinite fun _ => isCompact_closedBall x d
  have ordered_dist (i j : I) (hij : i ≤ j) : dist i j = (j:ℝ)-(i:ℝ) := by
    change |(i:ℝ)-(j:ℝ)| = _
    rw [abs_of_nonpos (sub_nonpos.mpr (show (i:ℝ) ≤ j from hij))]
    ring
  let E (s : Finset I) := insert o (insert e s)
  let C (s : Finset I) : Set (I → X) := {f | f ∈ D ∧ f o=x ∧ f e=y ∧
    ∀ i ∈ E s, ∀ j ∈ E s, dist (f i) (f j) ≤ dist i j}
  have hClosed (s : Finset I) : IsClosed (C s) := by
    have hs : C s = D ∩ ({f | f o=x} ∩ ({f | f e=y} ∩
        ⋂ (i : I) (_ : i ∈ E s) (j : I) (_ : j ∈ E s), {f | dist (f i) (f j) ≤ dist i j})) := by
      ext f
      simp only [C,mem_ofPred_eq,mem_inter_iff,mem_iInter]
    rw [hs]
    refine hD.isClosed.inter ((isClosed_eq (continuous_apply o) continuous_const).inter
      ((isClosed_eq (continuous_apply e) continuous_const).inter ?_))
    exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le ((continuous_apply i).dist (continuous_apply j)) continuous_const
  have hNonempty (s : Finset I) : (C s).Nonempty := by
    induction s using Finset.induction_on with
    | empty =>
      let f (u : I) := if u=o then x else y
      have hB : f ∈ D := by
        intro i
        by_cases hi : i = o
        · simpa [f, hi] using mem_closedBall_self (x := x) (show 0 ≤ d from dist_nonneg)
        · simp [f, hi, mem_closedBall, dist_comm y x, d]
      have hO : f o=x := ite_eq_left rfl
      have hE : f e=y := by
        by_cases he : e=o
        · have hd : d=0 := congrArg Subtype.val he
          exact (ite_eq_left he).trans (dist_eq_zero.mp hd)
        · exact ite_eq_right he
      refine ⟨f,hB,hO,hE,?_⟩
      intro i hi j hj
      have hi' : i=o ∨ i=e := by simpa [E] using hi
      have hj' : j=o ∨ j=e := by simpa [E] using hj
      rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
      · simp
      · rw [hO,hE,ordered_dist o e (show (0:ℝ) ≤ d from dist_nonneg)]
        exact le_of_eq (sub_zero d).symm
      · rw [hE,hO,dist_comm y x,dist_comm e o,ordered_dist o e (show (0:ℝ) ≤ d from dist_nonneg)]
        exact le_of_eq (sub_zero d).symm
      · simp
    | @insert t s _hns ih =>
      obtain ⟨f,hB,hO,hE,hDist⟩ := ih
      have hEn : E (insert t s) = insert t (E s) := by
        ext i
        simp [E,or_left_comm]
      by_cases ht : t ∈ E s
      · refine ⟨f,hB,hO,hE,?_⟩
        rw [hEn,Finset.insert_eq_of_mem ht]
        exact hDist
      let L := (E s).filter (· ≤ t)
      let R := (E s).filter (t ≤ ·)
      have hL : L.Nonempty := ⟨o,Finset.mem_filter.mpr ⟨by simp [E],t.property.1⟩⟩
      have hR : R.Nonempty := ⟨e,Finset.mem_filter.mpr ⟨by simp [E],t.property.2⟩⟩
      let l := L.max' hL
      let r := R.min' hR
      obtain ⟨hl,hlt⟩ := Finset.mem_filter.mp (L.max'_mem hL)
      obtain ⟨hr,htr⟩ := Finset.mem_filter.mp (R.min'_mem hR)
      have hLeft : dist x (f l) ≤ (l : ℝ) := by
        have h := (hDist o (by simp [E]) l hl).trans_eq (ordered_dist o l l.property.1)
        rw [hO] at h
        simpa only [show (o : ℝ) = 0 from rfl, sub_zero] using h
      have he : dist (f l) (f r) = (r:ℝ)-(l:ℝ) := by
        apply le_antisymm ((hDist l hl r hr).trans_eq (ordered_dist l r (hlt.trans htr)))
        have h2 := (hDist r hr e (by simp [E])).trans_eq (ordered_dist r e r.property.2)
        rw [hE] at h2
        change dist (f r) y ≤ d-(r:ℝ) at h2
        have ht1 := dist_triangle x (f l) y
        have ht2 := dist_triangle (f l) (f r) y
        change d ≤ _ at ht1
        linarith
      obtain ⟨v,hvLeft,hvRight⟩ := hSplit (f l) (f r) ((t:ℝ)-(l:ℝ))
        (sub_nonneg.mpr (show (l:ℝ) ≤ t from hlt))
        (by rw [he]; exact sub_le_sub_right (show (t:ℝ) ≤ r from htr) _)
      let g (u : I) := if u=t then v else f u
      have hBV : v ∈ closedBall x d := by
        rw [mem_closedBall, dist_comm v x]
        exact (dist_triangle x (f l) v).trans (by linarith only [hLeft, hvLeft, t.property.2])
      have hBG : g ∈ D := by
        intro i
        by_cases h : i = t
        · simpa only [g, h, ite_true] using hBV
        · simpa only [g, h, ite_false] using hB i
      have hg (u : I) (hu : u ∈ E s) : g u=f u := ite_eq_right (by exact fun h => ht (h ▸ hu))
      have hgt : g t=v := ite_eq_left rfl
      have hNew (u : I) (hu : u ∈ E s) : dist (g u) (g t) ≤ dist u t := by
        rw [hg u hu,hgt]
        rcases le_total u t with h | h
        · have hul : u ≤ l := L.le_max' _ (Finset.mem_filter.mpr ⟨hu,h⟩)
          have hd := (hDist u hu l hl).trans_eq (ordered_dist u l hul)
          rw [ordered_dist u t h]
          exact (dist_triangle (f u) (f l) v).trans (by linarith)
        · have hru : r ≤ u := R.min'_le _ (Finset.mem_filter.mpr ⟨hu,h⟩)
          have hd := (hDist r hr u hu).trans_eq (ordered_dist r u hru)
          rw [dist_comm (f u) v,dist_comm u t,ordered_dist t u h]
          exact (dist_triangle v (f r) (f u)).trans (by linarith [he])
      refine ⟨g,hBG,(hg o (by simp [E])).trans hO,(hg e (by simp [E])).trans hE,?_⟩
      rw [hEn]
      intro i hi j hj
      rcases Finset.mem_insert.mp hi with hit | hi
      · subst i
        rcases Finset.mem_insert.mp hj with hjt | hj
        · subst j
          simp
        · simpa only [dist_comm] using hNew j hj
      · rcases Finset.mem_insert.mp hj with hjt | hj
        · subst j
          exact hNew i hi
        · rw [hg i hi,hg j hj]
          exact hDist i hi j hj
  have hDirected : Directed (· ⊇ ·) C := by
    intro s t
    refine ⟨s∪t,?_,?_⟩
    all_goals
      intro f hf
      refine ⟨hf.1,hf.2.1,hf.2.2.1,?_⟩
      intro i hi j hj
      apply hf.2.2.2 i _ j _
      all_goals first | (simp only [E,Finset.mem_insert,Finset.mem_union] at *; tauto)
  obtain ⟨f,hf⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C
    hDirected hNonempty (fun s => hD.of_isClosed_subset (hClosed s) (fun _ hf => hf.1)) hClosed
  have hBase := mem_iInter.mp hf ∅
  have hO := hBase.2.1
  have hE := hBase.2.2.1
  have hUpper (i j : I) : dist (f i) (f j) ≤ dist i j := by
    exact (mem_iInter.mp hf {i,j}).2.2.2 i (by simp [E]) j (by simp [E])
  have hExact (i j : I) (hij : i ≤ j) : dist (f i) (f j) = dist i j := by
    apply le_antisymm (hUpper i j)
    have h1 := (hUpper o i).trans_eq (ordered_dist o i i.property.1)
    have h2 := (hUpper j e).trans_eq (ordered_dist j e j.property.2)
    rw [hO] at h1
    rw [hE] at h2
    change dist x (f i) ≤ (i:ℝ)-0 at h1
    change dist (f j) y ≤ d-(j:ℝ) at h2
    have ht1 := dist_triangle x (f i) y
    have ht2 := dist_triangle (f i) (f j) y
    change d ≤ _ at ht1
    rw [ordered_dist i j hij]
    linarith
  refine ⟨f,Isometry.of_dist_eq ?_,hO,hE⟩
  intro i j
  rcases le_total i j with hij | hji
  · exact hExact i j hij
  · simpa only [dist_comm] using hExact j i hji

end WP.V5.Brownian.TangentCoding

namespace WP.V5.Brownian.TangentCoding

open WP.V5.MeasuredGeometry WP.V5.MeasuredGeometry.CompactBallRestriction
open WP.V5.Brownian.MeasuredReroot
open scoped unitInterval

/-- The literal finite-contour sphere, rooted at any actual contour time,
has a radial geodesic in its original quotient metric. -/
theorem actual_unit_contour_root_geodesic (w : LifetimeLabelPaths) (t : I)
    (hSeam : w.2 1 = w.2 0) :
    RootGeodesic (originalMeasuredSphereLimitAt 1 zero_lt_one w t).toPointedMeasured := by
  let X := finiteCodePointedMeasured 1 zero_le_one w.1 w.2 w.2.continuous
  let Y : CompactPointedMeasured :=
    { X with toPointedMeasured := { X.toPointedMeasured with root := unitContourProjection w t } }
  change RootGeodesic (scaleCompact Y 1 zero_lt_one 1).toPointedMeasured
  apply rootGeodesic_scaleCompact
  intro y
  apply proper_geodesic_of_exact_radial_split
  intro x z a ha hAz
  obtain ⟨v,hL,hR⟩ := actual_finiteContour_inward_point 1 w.1 w.2 w.2.continuous hSeam x z a ha
  refine ⟨v,hL,?_⟩
  exact hR.trans_eq (max_eq_right (sub_nonneg.mpr hAz))

end WP.V5.Brownian.TangentCoding
