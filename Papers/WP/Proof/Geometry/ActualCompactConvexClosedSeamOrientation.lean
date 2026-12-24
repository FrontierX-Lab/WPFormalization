import Papers.WP.Proof.Geometry.ActualFrontierSignedCycle
import Papers.WP.Proof.Geometry.CompactConvexSurfaceBoundaryCharts
import Papers.WP.Proof.Geometry.ActualFacetComparisonSides

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric unitInterval _root_.Topology

namespace WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces
open WP.Geometry.HyperbolicDirichlet WP.Geometry.EuclideanConvexFan
open WP.Topology.RationalNativeGraph

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (C : Set ℍ) (o : ℍ) (hInv : Invariant Γ C)
variable {ι : Type*} [Fintype ι] (f : ι → ℂ →ᴬ[ℝ] ℝ)
variable (hcompact : IsCompact (affineRegion f))
variable (hmodel : klein '' fundamentalDomain Γ C o = affineRegion f)
variable (hcenter : klein o ∈ interior (affineRegion f))

include hInv hmodel in
omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- Every point of a whole translated true face is on the genuine comparison line.
The comparison comes from an actual second lift, not a supplied supporting equation. -/
lemma translated_true_face_comparison_zero (e : TrueFace f) (z : ℍ)
    (hz : klein z ∈ faceOpen f hcompact e) (γ : Γ)
    (hγz : γ • z ∈ fundamentalDomain Γ C o) :
    ∀ w ∈ e.val, kleinDistanceForm o (γ⁻¹ • o) w = 0 := by
  have hzK : z ∈ fundamentalDomain Γ C o := by
    have hh := (face_isExtreme f e).1 (faceOpen_subset f hcompact e hz)
    rw [← hmodel] at hh
    exact klein_injective.mem_set_image.mp hh
  have hcontact : z ∈ restrictedContact Γ C o γ⁻¹ := by
    rw [restrictedContact_eq_overlap Γ C o hInv]
    exact ⟨hzK, mem_smul_set_iff_inv_smul_mem.mpr (by simpa using hγz)⟩
  have hend := face_endpoints_spec f hcompact e
  have hle (w : ℂ) (hw : w ∈ affineRegion f) :
      kleinDistanceForm o (γ⁻¹ • o) w ≤ 0 := by
    rw [← hmodel] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    exact (dist_le_iff_klein_halfplane o _ v).mp (hv.1 γ⁻¹)
  have hzero := distanceForm_zero_endpoints_of_openSegment o (γ⁻¹ • o)
    (faceStart f hcompact e) (faceFinish f hcompact e) (klein z) hz
    (hle _ hend.2.1.1) (hle _ hend.2.2.1.1)
    ((dist_eq_iff_kleinDistanceForm_zero o _ z).mp hcontact.2.2)
  intro w hw
  rw [hend.2.2.2] at hw
  obtain ⟨a, b, _, _, hab, he⟩ := hw
  rw [← he, kleinDistanceForm_combo _ _ _ _ _ _ hab, hzero.1, hzero.2]
  simp

include hcompact in
omit [Fintype ι] [DiscreteTopology Γ] in
/-- The same actual cyclic orientation and metric comparison have opposite signs. -/
lemma compact_cyclic_comparison_orientation [Finite ι]
    (i : Fin (affineVertices f).card) (γ : Γ) (hγ : γ ≠ 1)
    (ha : kleinDistanceForm o (γ • o) (orderedAffineVertex f (klein o) hcenter i) = 0)
    (hb : kleinDistanceForm o (γ • o)
      (orderedAffineVertex f (klein o) hcenter (finRotate (affineVertices f).card i)) = 0) :
    ∃ t : ℝ, t < 0 ∧ ∀ w,
      orient (orderedAffineVertex f (klein o) hcenter i)
        (orderedAffineVertex f (klein o) hcenter (finRotate (affineVertices f).card i)) w =
      t * kleinDistanceForm o (γ • o) w := by
  let a := orderedAffineVertex f (klein o) hcenter i
  let b := orderedAffineVertex f (klein o) hcenter (finRotate (affineVertices f).card i)
  have hfc : 0 < orientedFacetAffine a b (klein o) := by
    rw [orientedFacetAffine_apply]
    exact orderedAffineVertex_center_left f hcompact (klein o) hcenter i
  have hgc : kleinDistanceForm o (γ • o) (klein o) < 0 := by
    have hle := (dist_le_iff_klein_halfplane o (γ • o) o).mp
      (show dist o o ≤ dist o (γ • o) by simp)
    apply lt_of_le_of_ne hle
    intro he
    have hd := (dist_eq_iff_kleinDistanceForm_zero o (γ • o) o).mpr he
    apply hγ
    exact IsCancelSMul.eq_one_of_smul ((dist_eq_zero.mp
      (by simpa only [dist_self] using hd.symm)).symm)
  obtain ⟨t, _, ht⟩ := affine_zero_pair_proportional (orientedFacetAffine a b)
    (kleinComparisonAffine o (γ • o)) (klein o) a b
    (orderedAffineVertex_ne_center f (klein o) hcenter i)
    (orderedAffineVertex_gap_im_pos f hcompact (klein o) hcenter i).ne'
    (by rw [orientedFacetAffine_apply, orient_self_left])
    (by rw [orientedFacetAffine_apply, orient_self_right]) ha hb hfc.ne' hgc.ne
  have hnegative : t < 0 := by
    by_contra hn
    have hh := mul_nonpos_of_nonneg_of_nonpos (le_of_not_gt hn) hgc.le
    have he := ht (klein o)
    rw [kleinComparisonAffine_apply] at he
    rw [← he] at hh
    exact hfc.not_ge hh
  exact ⟨t, hnegative, fun w => by
    simpa only [orientedFacetAffine_apply, kleinComparisonAffine_apply] using ht w⟩

include hInv hmodel in
omit [DiscreteTopology Γ] in
/-- A nonidentity deck lift reverses the cyclic orientation toward the original center.
This uses its actual inverse site, and does not compare collapsed quotient endpoints. -/
lemma cyclic_deck_images_center_negative
    (i : Fin (affineVertices f).card) (z : ℍ)
    (hz : klein z ∈ faceOpen f hcompact (cyclicTrueFace f hcompact (klein o) hcenter i))
    (γ : Γ) (hγ : γ ≠ 1) (hγz : γ • z ∈ fundamentalDomain Γ C o) :
    orient
      (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℝ)))
        (orderedAffineVertex f (klein o) hcenter i))
      (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℝ)))
        (orderedAffineVertex f (klein o) hcenter (finRotate (affineVertices f).card i)))
      (klein o) < 0 := by
  let a := orderedAffineVertex f (klein o) hcenter i
  let b := orderedAffineVertex f (klein o) hcenter (finRotate (affineVertices f).card i)
  have hzero := translated_true_face_comparison_zero Γ C o hInv f hcompact hmodel
    (cyclicTrueFace f hcompact (klein o) hcenter i) z hz γ hγz
  have ha : a ∈ (cyclicTrueFace f hcompact (klein o) hcenter i).val := by
    rw [cyclicTrueFace_spec]
    exact left_mem_segment ℝ _ _
  have hb : b ∈ (cyclicTrueFace f hcompact (klein o) hcenter i).val := by
    rw [cyclicTrueFace_spec]
    exact right_mem_segment ℝ _ _
  obtain ⟨t, ht, he⟩ := compact_cyclic_comparison_orientation Γ o f hcompact hcenter
    i γ⁻¹ (inv_ne_one.mpr hγ) (hzero a ha) (hzero b hb)
  have hq : γ⁻¹ • o ≠ o := fun h => (inv_ne_one.mpr hγ) (IsCancelSMul.eq_one_of_smul h)
  have hneg : orient a b (klein (γ⁻¹ • o)) < 0 := by
    rw [he]
    exact mul_neg_of_neg_of_pos ht (kleinDistanceForm_at_site_pos o _ hq)
  have hn (k : Fin (affineVertices f).card) :
      ‖orderedAffineVertex f (klein o) hcenter k‖ ≤ 1 := by
    rw [← klein_orderedFundamentalVertex Γ C o f hmodel hcenter k]
    exact (klein_norm_lt_one _).le
  have h := (slKlein_orient_negative_iff (γ : SL(2, ℝ)) a b (klein (γ⁻¹ • o))
    (hn i) (hn (finRotate (affineVertices f).card i)) (klein_norm_lt_one _).le).mpr hneg
  rw [kleinAction_klein] at h
  change orient (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℝ))) a)
    (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℝ))) b)
    (klein (γ • (γ⁻¹ • o))) < 0 at h
  rw [smul_inv_smul] at h
  exact h

include hInv hmodel in
omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- Endpoint permutation of the genuine whole-face deck interval homeomorphism.
This concerns distinct upstairs endpoint values even when the quotient edge is a loop. -/
lemma deck_native_endpoint_images (e d : TrueFace f) (z : ℍ)
    (hz : klein z ∈ faceOpen f hcompact e) (γ : Γ)
    (hw : klein (γ • z) ∈ faceOpen f hcompact d) :
    let g := Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℝ))
    (kleinAction g (faceStart f hcompact e) = faceStart f hcompact d ∧
      kleinAction g (faceFinish f hcompact e) = faceFinish f hcompact d) ∨
    (kleinAction g (faceStart f hcompact e) = faceFinish f hcompact d ∧
      kleinAction g (faceFinish f hcompact e) = faceStart f hcompact d) := by
  let φ := deckFaceParameter Γ C o f hcompact hmodel hInv e d z hz γ hw
  obtain ⟨r, hr₀, hr₁⟩ := intervalHomeomorph_endpoints φ
  have hm (t : I) :
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℝ)))
        (AffineMap.lineMap (faceStart f hcompact e) (faceFinish f hcompact e) (t : ℝ)) =
      AffineMap.lineMap (faceStart f hcompact d) (faceFinish f hcompact d) (φ t : ℝ) := by
    have hh := congrArg klein
      (deckFaceParameter_arc Γ C o f hcompact hmodel hInv e d z hz γ hw t)
    have hact : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℝ)))
        (klein (nativeFaceArc Γ C o f hcompact hmodel e t)) =
        klein (γ • (nativeFaceArc Γ C o f hcompact hmodel e t).val) :=
      kleinAction_klein _ _
    rw [← hact, klein_nativeFaceArc, klein_nativeFaceArc] at hh
    exact hh.symm
  have h₀ := hm 0
  have h₁ := hm 1
  rw [hr₀] at h₀
  rw [hr₁] at h₁
  cases r
  · left
    exact ⟨by simpa [turn] using h₀, by simpa [turn] using h₁⟩
  · right
    exact ⟨by simpa [turn] using h₀, by simpa [turn] using h₁⟩

include hInv hmodel in
omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- Actual cyclic endpoint images are an unordered endpoint permutation first. -/
lemma cyclic_deck_endpoint_images_unordered
    (i j : Fin (affineVertices f).card) (z : ℍ)
    (hz : klein z ∈ faceOpen f hcompact (cyclicTrueFace f hcompact (klein o) hcenter i))
    (γ : Γ)
    (hw : klein (γ • z) ∈
      faceOpen f hcompact (cyclicTrueFace f hcompact (klein o) hcenter j)) :
    let p := orderedAffineVertex f (klein o) hcenter
    let next := finRotate (affineVertices f).card
    let g := Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℝ))
    (kleinAction g (p i) = p j ∧ kleinAction g (p (next i)) = p (next j)) ∨
    (kleinAction g (p i) = p (next j) ∧ kleinAction g (p (next i)) = p j) := by
  have hi := cyclicFace_native_endpoints f hcompact (klein o) hcenter i
  have hj := cyclicFace_native_endpoints f hcompact (klein o) hcenter j
  have hn := deck_native_endpoint_images Γ C o hInv f hcompact hmodel
    (cyclicTrueFace f hcompact (klein o) hcenter i)
    (cyclicTrueFace f hcompact (klein o) hcenter j) z hz γ hw
  rcases hi with ⟨hi₀, hi₁⟩ | ⟨hi₀, hi₁⟩ <;>
    rcases hj with ⟨hj₀, hj₁⟩ | ⟨hj₀, hj₁⟩ <;>
    rcases hn with ⟨hn₀, hn₁⟩ | ⟨hn₀, hn₁⟩ <;> simp_all

include hInv hmodel in
omit [DiscreteTopology Γ] in
/-- The actual nonunit deck lift swaps the two original cyclic endpoint values.
Metric comparison and the true SL orientation rule out the preserving permutation. -/
theorem cyclic_deck_endpoints_reverse
    (i j : Fin (affineVertices f).card) (z : ℍ)
    (hz : klein z ∈ faceOpen f hcompact (cyclicTrueFace f hcompact (klein o) hcenter i))
    (γ : Γ) (hγ : γ ≠ 1)
    (hw : klein (γ • z) ∈
      faceOpen f hcompact (cyclicTrueFace f hcompact (klein o) hcenter j)) :
    let p := orderedAffineVertex f (klein o) hcenter
    let next := finRotate (affineVertices f).card
    let g := Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℝ))
    kleinAction g (p i) = p (next j) ∧ kleinAction g (p (next i)) = p j := by
  have hwK : γ • z ∈ fundamentalDomain Γ C o := by
    have hh := (face_isExtreme f (cyclicTrueFace f hcompact (klein o) hcenter j)).1
      (faceOpen_subset f hcompact _ hw)
    rw [← hmodel] at hh
    exact klein_injective.mem_set_image.mp hh
  have hnegative := cyclic_deck_images_center_negative Γ C o hInv f hcompact hmodel hcenter
    i z hz γ hγ hwK
  rcases cyclic_deck_endpoint_images_unordered Γ C o hInv f hcompact hmodel hcenter
      i j z hz γ hw with hsame | hreverse
  · rw [hsame.1, hsame.2] at hnegative
    exact ((orderedAffineVertex_center_left f hcompact (klein o) hcenter j).not_ge
      hnegative.le).elim
  · exact hreverse

end WP.Geometry.HyperbolicModel.ConvexDomain
