import Vendor.BorsukUlam.BorsukUlam
import Mathlib.SetTheory.Cardinal.Order
import Papers.WP.Proof.Spectral.ActualFullSmallSpectrum.SeparatedAntipodalCover

/-! The size obstruction for a separated antipodal cover of a Euclidean sphere. -/

noncomputable section

open Set Metric Filter Topology

namespace WP.V5.Spectral.Classical

private abbrev unitSphere (m : ℕ) := sphere (0 : EuclideanSpace ℝ (Fin m)) 1

/-- The antipodal map on the concrete finite-dimensional unit sphere. -/
def euclideanUnitSphereAntipode {m : ℕ} (x : unitSphere m) : unitSphere m :=
  ⟨-x.val, by simpa only [mem_sphere_zero_iff_norm, norm_neg] using x.property⟩

/-- A separated antipodal cover must have at least as many strata as the
ambient real dimension of its sphere. -/
theorem euclidean_unit_sphere_antipodal_cover_dimension_le
    {m k : ℕ} (A : Fin k → Set (unitSphere m))
    (hSep : ∀ i x, x ∈ A i → x ∉ closure (euclideanUnitSphereAntipode '' A i))
    (hCover : ∀ x, ∃ i, x ∈ A i ∨ x ∈ euclideanUnitSphereAntipode '' A i) :
    m ≤ k := by
  classical
  by_contra! hDim
  let j := @euclideanUnitSphereAntipode m
  have hj : Function.Involutive j := fun x => Subtype.ext (neg_neg x.val)
  have hIso : Isometry j := isometry_iff_dist_eq.mpr fun x y => dist_neg_neg x.val y.val
  obtain ⟨F, hF, hOdd, hNe⟩ := exists_odd_continuous_map_of_separated_strata j hj hIso A hSep hCover
  let G (x : EuclideanSpace ℝ (Fin m)) : Fin k → ℝ :=
    if h : x ∈ unitSphere m then F ⟨x, h⟩ else 0
  have hG (x : unitSphere m) : G x.val = F x := dite_eq_left x.property
  have hCont : ContinuousOn G (unitSphere m) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hEq : (unitSphere m).domRestrict G = F := funext hG
    rw [hEq]
    exact hF
  have hNeg (x : EuclideanSpace ℝ (Fin m)) : -x ∈ unitSphere m ↔ x ∈ unitSphere m := by
    simp only [unitSphere, mem_sphere_zero_iff_norm, norm_neg]
  have hGOdd : Function.Odd G := by
    intro x
    by_cases hx : x ∈ unitSphere m
    · exact (hG (j ⟨x, hx⟩)).trans ((hOdd ⟨x,hx⟩).trans (congrArg Neg.neg (hG ⟨x,hx⟩)).symm)
    · have hnx : -x ∉ unitSphere m := fun hn => hx ((hNeg x).mp hn)
      simp only [G, dite_eq_right hx, dite_eq_right hnx, neg_zero]
  obtain ⟨x, hx, hxZ⟩ := borsukUlam hDim G hCont hGOdd
  exact hNe ⟨x, hx⟩ ((hG ⟨x, hx⟩).symm.trans hxZ)

/-- Antipodally invariant strata with locally constant labels that separate
each antipodal pair satisfy the same obstruction. The labels need only be
locally constant among points in one stratum. -/
theorem euclidean_unit_sphere_dimension_le_of_strata_labels
    {m k : ℕ} {Label : Type*}
    (stratum : unitSphere m → Fin k) (label : unitSphere m → Label)
    (hStratum : ∀ x, stratum (euclideanUnitSphereAntipode x) = stratum x)
    (hUnequal : ∀ x, label (euclideanUnitSphereAntipode x) ≠ label x)
    (hLocal : ∀ x, ∀ᶠ y in 𝓝 x, stratum y = stratum x → label y = label x) :
    m ≤ k := by
  classical
  let j := @euclideanUnitSphereAntipode m
  have hj : Function.Involutive j := fun x => Subtype.ext (neg_neg x.val)
  have hIso : Isometry j := isometry_iff_dist_eq.mpr fun x y => dist_neg_neg x.val y.val
  obtain ⟨order, _⟩ := exists_wellFoundedLT Label
  let A (i : Fin k) : Set (unitSphere m) :=
    {x | stratum x = i ∧ label x < label (j x)}
  have hCover (x : unitSphere m) : ∃ i, x ∈ A i ∨ x ∈ j '' A i := by
    refine ⟨stratum x, ?_⟩
    rcases lt_or_gt_of_ne (hUnequal x).symm with hlt | hgt
    · exact Or.inl ⟨rfl, hlt⟩
    · exact Or.inr ⟨j x, ⟨hStratum x, by simpa only [hj x] using hgt⟩, hj x⟩
  have hSep (i : Fin k) (x : unitSphere m) (hx : x ∈ A i) : x ∉ closure (j '' A i) := by
    have hAtAntipode : ∀ᶠ y in 𝓝 x, stratum (j y) = stratum (j x) → label (j y) = label (j x) :=
      (hIso.continuous.continuousAt.tendsto).eventually (hLocal (j x))
    intro hClosure
    apply (mem_closure_iff_frequently.mp hClosure)
    filter_upwards [hLocal x, hAtAntipode] with y hNear hNear'
    rintro ⟨z, hz, rfl⟩
    have hsz : stratum z = stratum x := hz.1.trans hx.1.symm
    have hLabel : label (j z) = label x := hNear ((hStratum z).trans hsz)
    have hLabel' : label z = label (j x) := by
      have he := hNear' (by rw [hj z, hStratum x, hsz])
      simpa only [hj z] using he
    exact (lt_asymm hx.2) (by simpa only [hLabel, hLabel'] using hz.2)
  exact euclidean_unit_sphere_antipodal_cover_dimension_le A hSep hCover

end WP.V5.Spectral.Classical
