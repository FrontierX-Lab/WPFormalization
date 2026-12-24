import Papers.WP.Proof.Geometry.CircularPrincipalCut
import Papers.WP.Proof.Geometry.SupportingConeVertices

noncomputable section
open Set Metric
open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces WP.Geometry.PlanarVertices

namespace WP.Geometry.CircularSectors

/-- A genuine nonconstant supporting comparison is strictly negative at the actual interior
center, so a contact point is never that center. -/
theorem supporting_value_at_center_neg {ι : Type*} (f : ι → ℂ →ᴬ[ℝ] ℝ)
    (i : ι) (hi : (f i).contLinear ≠ 0) (c : ℂ) (hc : c ∈ interior (affineRegion f)) :
    f i c < 0 := by
  apply lt_of_le_of_ne (interior_subset hc i)
  intro heq
  exact Set.disjoint_left.mp disjoint_interior_frontier hc
    (affineContact_subset_frontier f i hi ⟨interior_subset hc, heq⟩)

/-- Distinct points of one real supporting contact have nonparallel center rays. -/
theorem supporting_ratio_im_ne_zero {ι : Type*} (f : ι → ℂ →ᴬ[ℝ] ℝ)
    (i : ι) (hi : (f i).contLinear ≠ 0) (c : ℂ) (hc : c ∈ interior (affineRegion f))
    {a b : ℂ} (ha : a ∈ affineContact f i) (hb : b ∈ affineContact f i) (hab : a ≠ b) :
    ((b - c) / (a - c)).im ≠ 0 := by
  have hfc := supporting_value_at_center_neg f i hi c hc
  have ha0 : a - c ≠ 0 := by
    intro hz
    have he := sub_eq_zero.mp hz
    rw [he] at ha
    linarith [ha.2]
  intro him
  let r := ((b - c) / (a - c)).re
  have hr : (b - c) / (a - c) = (r : ℂ) := by
    apply Complex.ext
    · rfl
    · simpa only [Complex.ofReal_im] using him
  have hratio : b - c = r • (a - c) := by
    have hh := congrArg (fun z : ℂ => z * (a - c)) hr
    simpa only [div_mul_cancel₀ _ ha0, Complex.real_smul] using hh
  have hLa : (f i).contLinear (a - c) = f i a - f i c := (f i).contLinear_map_vsub a c
  have hLb : (f i).contLinear (b - c) = f i b - f i c := (f i).contLinear_map_vsub b c
  have hh := congrArg (f i).contLinear hratio
  rw [map_smul, hLa, hLb, ha.2, hb.2] at hh
  change 0 - f i c = r * (0 - f i c) at hh
  have hr1 : r = 1 := by nlinarith
  rw [hr1, one_smul] at hratio
  exact hab (by simpa using (congrArg (fun z : ℂ => z + c) hratio).symm)

/-- Both determinant signs are retained: every genuine contact pair admits one of the two
actual orientations with a proper positive quotient angle, without an orientation input. -/
theorem supporting_pair_has_positive_orientation {ι : Type*} (f : ι → ℂ →ᴬ[ℝ] ℝ)
    (i : ι) (hi : (f i).contLinear ≠ 0) (c : ℂ) (hc : c ∈ interior (affineRegion f))
    {a b : ℂ} (ha : a ∈ affineContact f i) (hb : b ∈ affineContact f i) (hab : a ≠ b) :
    ∃ u v : ℂ, ((u = a ∧ v = b) ∨ (u = b ∧ v = a)) ∧
      0 < ((v - c) / (u - c)).im := by
  have hn := supporting_ratio_im_ne_zero f i hi c hc ha hb hab
  rcases lt_or_gt_of_ne hn with hneg | hpos
  · refine ⟨b, a, Or.inr ⟨rfl, rfl⟩, ?_⟩
    have hz : (b - c) / (a - c) ≠ 0 := by
      intro he
      have hh := congrArg Complex.im he
      exact hn hh
    have hInv : (a - c) / (b - c) = ((b - c) / (a - c))⁻¹ := by rw [inv_div]
    rw [hInv, Complex.inv_im]
    exact div_pos (neg_pos.mpr hneg) (Complex.normSq_pos.mpr hz)
  · exact ⟨a, b, Or.inl ⟨rfl, rfl⟩, hpos⟩

/-- The proper circular interval between the correctly oriented actual contact endpoints
contains exactly those two actual extreme vertices.  Its principal-argument description
includes the wrapping two-tail interval, rather than silently dropping the closing edge. -/
theorem supporting_circular_extremes_eq_pair {ι : Type*} (f : ι → ℂ →ᴬ[ℝ] ℝ)
    (i : ι) (hi : (f i).contLinear ≠ 0) (c : ℂ) (hc : c ∈ interior (affineRegion f))
    {a b : ℂ} (ha : a ∈ affineContact f i) (hb : b ∈ affineContact f i)
    (hae : a ∈ (affineRegion f).extremePoints ℝ)
    (hbe : b ∈ (affineRegion f).extremePoints ℝ) (hab : a ≠ b) :
    ∃ u v : ℂ, ((u = a ∧ v = b) ∨ (u = b ∧ v = a)) ∧
      0 < ((v - c) / (u - c)).im ∧
      (affineRegion f).extremePoints ℝ ∩ {x | x - c ∈ principalCircularInterval (u - c) (v - c)} =
        {u, v} := by
  obtain ⟨u, v, horient, hpos⟩ := supporting_pair_has_positive_orientation f i hi c hc ha hb hab
  have hu : u ∈ affineContact f i := by rcases horient with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [ha, hb]
  have hv : v ∈ affineContact f i := by rcases horient with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hb, ha]
  have hue : u ∈ (affineRegion f).extremePoints ℝ := by
    rcases horient with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hae, hbe]
  have hve : v ∈ (affineRegion f).extremePoints ℝ := by
    rcases horient with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hbe, hae]
  have hu0 : u - c ≠ 0 := sub_ne_zero.mpr (extreme_ne_interior_center _ c hc hue)
  have hv0 : v - c ≠ 0 := sub_ne_zero.mpr (extreme_ne_interior_center _ c hc hve)
  refine ⟨u, v, horient, hpos, ?_⟩
  ext x
  constructor
  · rintro ⟨hx, hsector⟩
    have hx0 := sub_ne_zero.mpr (extreme_ne_interior_center _ c hc hx)
    have hs := (properSector_iff_principalCircularInterval (u - c) (v - c) (x - c)
      hu0 hv0 hx0 hpos).mpr hsector
    obtain ⟨s, t, hs, ht, hcone⟩ :=
      (mem_properCircularSector_iff_positiveCone (u - c) (v - c) (x - c) hu0 hx0 hpos).mp hs
    exact extreme_in_supporting_cone_is_endpoint f i hi c hc hu hv hx s t hs ht hcone
  · intro hx
    rcases hx with rfl | rfl
    · refine ⟨hue, ?_⟩
      apply (properSector_iff_principalCircularInterval _ _ _ hu0 hv0 hu0 hpos).mp
      apply (mem_properCircularSector_iff_positiveCone _ _ _ hu0 hu0 hpos).mpr
      exact ⟨1, 0, by norm_num, by norm_num, by simp⟩
    · refine ⟨hve, ?_⟩
      apply (properSector_iff_principalCircularInterval _ _ _ hu0 hv0 hv0 hpos).mp
      apply (mem_properCircularSector_iff_positiveCone _ _ _ hu0 hv0 hpos).mpr
      exact ⟨0, 1, by norm_num, by norm_num, by simp⟩

end WP.Geometry.CircularSectors
