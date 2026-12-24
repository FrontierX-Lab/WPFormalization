import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualGeodesicWaveSelection

/-! Either genuine closing cuff arc omits its two boundary intersections.
This leaves enough strict descent even when only the longer corner has
an essential tightened geodesic. -/

noncomputable section
set_option autoImplicit false

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint

variable {R : CofiniteSurfaceGroup}

/-- The interior target contacts of either short original cuff interval
have at most the full original crossing count less the two endpoints. -/
theorem actual_either_surgery_cuff_arc_budget
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (a b : ActualSimpleOriginalCurve R.val) (hNe : curveTrace a.val ≠ curveTrace b.val)
    (u v : ℝ) (huv : u ≠ v) (hShort : |v - u| < a.val.period)
    (hu : projection R.val (a.val.axis u) ∈ curveTrace b.val)
    (hv : projection R.val (a.val.axis v) ∈ curveTrace b.val) :
    ∃ K : Finset (OrbitSurface R.val),
      (∀ z ∈ uIoo u v, projection R.val (a.val.axis z) ∈ curveTrace b.val →
        projection R.val (a.val.axis z) ∈ K) ∧
      K.card + 2 ≤ actualCurveTraceIntersectionCount a b := by
  classical
  let p := min u v
  let q := max u v
  let f := projection R.val ∘ a.val.axis
  have hPQ : p < q := min_lt_max.mpr huv
  have hSpan : q - p = |v - u| := by
    rcases le_total u v with h | h
    · simp only [p,q,min_eq_left h,max_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
    · rw [show p = v from min_eq_right h,show q = u from max_eq_left h,
        abs_of_nonpos (sub_nonpos.mpr h)]
      ring
  have hFar : q < p + a.val.period := by linarith
  have hEnds : f p ∈ curveTrace b.val ∧ f q ∈ curveTrace b.val := by
    rcases le_total u v with h | h
    · simpa only [p,q,f,Function.comp_apply,min_eq_left h,max_eq_right h] using And.intro hu hv
    · simpa only [p,q,f,Function.comp_apply,min_eq_right h,max_eq_left h] using And.intro hv hu
  obtain ⟨F,hF,hCard⟩ := exists_actual_geodesic_intersection_times l a b hNe p
  have hp : p ∈ F := (hF p).mpr
    ⟨⟨le_rfl,lt_add_of_pos_right _ a.val.period_pos⟩,hEnds.1⟩
  have hq : q ∈ F.erase p := Finset.mem_erase.mpr
    ⟨hPQ.ne',(hF q).mpr ⟨⟨hPQ.le,hFar⟩,hEnds.2⟩⟩
  let H := (F.erase p).erase q
  refine ⟨H.image f,?_,?_⟩
  · intro z hz hHit
    have hz' : z ∈ Ioo p q := hz
    have hzF : z ∈ F := (hF z).mpr ⟨⟨hz'.1.le,hz'.2.trans hFar⟩,hHit⟩
    have hzH : z ∈ H := Finset.mem_erase.mpr
      ⟨hz'.2.ne,Finset.mem_erase.mpr ⟨hz'.1.ne',hzF⟩⟩
    exact Finset.mem_image.mpr ⟨z,hzH,rfl⟩
  · have h₀ := Finset.card_erase_add_one hp
    have h₁ := Finset.card_erase_add_one hq
    have hMass : H.card + 2 = F.card := by dsimp [H]; omega
    have hle := Finset.card_image_le (s := H) (f := f)
    omega

end WP.V5.BoundaryRelabelProposal
