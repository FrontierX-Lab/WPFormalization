import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.RibbonRailInterpolation

/-! Near an interior edge point the signed local rail chart covers its
own closed half-neighborhood. The two sides may be patched independently. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology

namespace WP.V5.Stage1.GeodesicNeighborhood

/-- Positive transverse derivative and the literal zero rail force the
local chart to preserve the sign of the transverse coordinate. -/
theorem exists_ribbon_rail_preserves_transverse_sign
    (f : ℝ × ℝ → ℝ × ℝ) (s : ℝ) (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))
    (hf : HasStrictFDerivAt f L (s,0)) (hTrans : 0 < (L (0,1)).2)
    (hFloor : ∀ᶠ t in 𝓝 s, f (t,0) = (t,0)) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ (s,0) ∈ U ∧
      ∀ p ∈ U, (0 ≤ (f p).2 ↔ 0 ≤ p.2) ∧ ((f p).2 ≤ 0 ↔ p.2 ≤ 0) := by
  let c := (L (0,1)).2
  have hc : 0 < c := hTrans
  obtain ⟨A,hA,hsA,hError⟩ := exists_nhds_square (hf.isLittleO.def (half_pos hc))
  obtain ⟨B,hB,hBO,hsB⟩ := mem_nhds_iff.mp hFloor
  let z : ℝ × ℝ → ℝ × ℝ := fun p => (p.1,0)
  have hZ : Continuous z := continuous_fst.prodMk continuous_const
  let U := (A ∩ z ⁻¹' A) ∩ (Prod.fst ⁻¹' B)
  refine ⟨U,(hA.inter (hA.preimage hZ)).inter (hBO.preimage continuous_fst),⟨⟨hsA,hsA⟩,hsB⟩,?_⟩
  intro p hp
  have hpB : p.1 ∈ B := hp.2
  have hpFloor : f (z p) = z p := hB hpB
  have hSub : p - z p = p.2 • ((0,1) : ℝ × ℝ) := by
    apply Prod.ext <;> simp [z,smul_eq_mul]
  have hSnd := (norm_snd_le (f p - f (z p) - L (p - z p))).trans
    (hError (show (p,z p) ∈ A ×ˢ A from hp.1))
  rw [hpFloor,hSub,map_smul,norm_smul] at hSnd
  have hEst : |(f p).2 - p.2 * c| ≤ c / 2 * |p.2| := by
    simpa [z,c,Real.norm_eq_abs,Prod.norm_def,smul_eq_mul] using hSnd
  rcases lt_trichotomy p.2 0 with h | h | h
  · have hNeg : (f p).2 < 0 := by
      have hP := mul_neg_of_pos_of_neg hc h
      have h := (abs_le.mp hEst).2
      rw [abs_of_neg ‹p.2 < 0›] at h
      linarith only [h,hP]
    simp [not_le.mpr h,not_le.mpr hNeg,h.le,hNeg.le]
  · have hZero : (f p).2 = 0 := by simpa [h] using hEst
    simp [h,hZero]
  · have hPos : 0 < (f p).2 := by
      have hP := mul_pos hc h
      have hh := (abs_le.mp hEst).1
      rw [abs_of_pos h] at hh
      linarith only [hh,hP]
    simp [not_le.mpr h,not_le.mpr hPos,h.le,hPos.le]

/-- Independent local charts on the two sides of an interior edge point
cover an ambient neighborhood with arbitrarily small parameters. -/
theorem exists_two_ribbon_rails_cover_near_edge
    (f g : ℝ × ℝ → ℝ × ℝ) (s : ℝ)
    (E H : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ))
    (he : ∀ p, E p = f p) (hh : ∀ p, H p = g p)
    (hE : (s,0) ∈ E.source) (hH : (s,0) ∈ H.source)
    (L M : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))
    (hf : HasStrictFDerivAt f L (s,0)) (hg : HasStrictFDerivAt g M (s,0))
    (hL : 0 < (L (0,1)).2) (hM : 0 < (M (0,1)).2)
    (hfFloor : ∀ᶠ t in 𝓝 s, f (t,0) = (t,0))
    (hgFloor : ∀ᶠ t in 𝓝 s, g (t,0) = (t,0))
    (S : Set (ℝ × ℝ)) (hS : IsOpen S) (hs : (s,0) ∈ S) :
    ∃ V : Set (ℝ × ℝ), IsOpen V ∧ (s,0) ∈ V ∧
      V ⊆ f '' (S ∩ {p | 0 ≤ p.2}) ∪ g '' (S ∩ {p | p.2 ≤ 0}) := by
  obtain ⟨U,hU,hsU,hSignU⟩ := exists_ribbon_rail_preserves_transverse_sign f s L hf hL hfFloor
  obtain ⟨W,hW,hsW,hSignW⟩ := exists_ribbon_rail_preserves_transverse_sign g s M hg hM hgFloor
  let A := (S ∩ U) ∩ E.source
  let B := (S ∩ W) ∩ H.source
  have hA : IsOpen A := (hS.inter hU).inter E.open_source
  have hB : IsOpen B := (hS.inter hW).inter H.open_source
  have hAs : A ⊆ E.source := fun _ h => h.2
  have hBs : B ⊆ H.source := fun _ h => h.2
  have hEA : IsOpen (E '' A) := E.isOpen_image_of_subset_source hA hAs
  have hHB : IsOpen (H '' B) := H.isOpen_image_of_subset_source hB hBs
  have hsE : E (s,0) = (s,0) := (he _).trans (show f (s,0) = (s,0) from hfFloor.self_of_nhds)
  have hsH : H (s,0) = (s,0) := (hh _).trans (show g (s,0) = (s,0) from hgFloor.self_of_nhds)
  let V := (E '' A) ∩ (H '' B)
  refine ⟨V,hEA.inter hHB,⟨⟨(s,0),⟨⟨hs,hsU⟩,hE⟩,hsE⟩,
    ⟨(s,0),⟨⟨hs,hsW⟩,hH⟩,hsH⟩⟩,?_⟩
  intro p hp
  rcases le_total 0 p.2 with h | h
  · obtain ⟨q,hq,heq⟩ := hp.1
    have hfq : f q = p := (he q).symm.trans heq
    exact Or.inl ⟨q,⟨hq.1.1,((hSignU q hq.1.2).1).mp (hfq ▸ h)⟩,hfq⟩
  · obtain ⟨q,hq,heq⟩ := hp.2
    have hgq : g q = p := (hh q).symm.trans heq
    exact Or.inr ⟨q,⟨hq.1.1,((hSignW q hq.1.2).2).mp (hgq ▸ h)⟩,hgq⟩

end WP.V5.Stage1.GeodesicNeighborhood
