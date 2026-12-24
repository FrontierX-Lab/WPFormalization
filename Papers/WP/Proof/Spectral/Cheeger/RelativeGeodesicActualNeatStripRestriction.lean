import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualNeatStripSide
import Mathlib.Topology.Homotopy.HSpaces

/-! Restricting an ambient strip embedding to the exact physical side. -/

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology

namespace WP.Spectral.RelativeGeodesic

private def neat_strip_width_homeomorph (δ : ℝ) (hδ : 0 < δ) :
    Ioo (-1 : ℝ) 1 ≃ₜ Ioo (-δ) δ where
  toFun s := ⟨δ * s.val,by
    constructor
    · simpa using mul_lt_mul_of_pos_left s.property.1 hδ
    · simpa using mul_lt_mul_of_pos_left s.property.2 hδ⟩
  invFun s := ⟨s.val / δ,by
    constructor
    · apply (lt_div_iff₀ hδ).mpr
      simpa using s.property.1
    · apply (div_lt_iff₀ hδ).mpr
      simpa using s.property.2⟩
  left_inv s := Subtype.ext (by change δ * s.val / δ = s.val; field_simp)
  right_inv s := Subtype.ext (by change δ * (s.val / δ) = s.val; field_simp)
  continuous_toFun := (continuous_const.mul continuous_subtype_val).subtype_mk _
  continuous_invFun := continuous_subtype_val.div_const δ |>.subtype_mk _

/-- An ambient chart whose exact physical preimage near the compact
zero section is the closed time strip restricts to an open relative tube. -/
theorem exists_actual_relative_neat_strip_open_embedding
    {Y : Type*} [TopologicalSpace Y] (L : Set Y) (a : unitInterval → L)
    (e : OpenPartialHomeomorph (ℝ × ℝ) Y) (G : Set (ℝ × ℝ))
    (hG : IsOpen G) (hGE : G ⊆ e.source) (hK : (Icc 0 1 ×ˢ {(0 : ℝ)}) ⊆ G)
    (hPhys : ∀ p ∈ G, e p ∈ L ↔ p.1 ∈ unitInterval)
    (hCore : ∀ t : unitInterval, e (t.val,0) = (a t).val)
    (W : Set L) (hW : e '' G ∩ L ⊆ (Subtype.val : L → Y) '' W) :
    ∃ E : unitInterval × Ioo (-1 : ℝ) 1 → L, IsOpenEmbedding E ∧ range E ⊆ W ∧
      ∀ t, E (t,⟨0, by norm_num⟩) = a t := by
  classical
  let K := Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)}
  obtain ⟨δ,hδ,hδG⟩ := (isCompact_Icc.prod isCompact_singleton : IsCompact K).exists_thickening_subset_open hG hK
  let B := (univ : Set ℝ) ×ˢ Ioo (-δ) δ
  let U := G ∩ B
  let S := unitInterval ×ˢ Ioo (-δ) δ
  have hU : IsOpen U := hG.inter (isOpen_univ.prod isOpen_Ioo)
  have hUS : U ⊆ e.source := inter_subset_left.trans hGE
  have hSU : S ⊆ U := by
    intro p hp
    refine ⟨hδG (mem_thickening_iff.mpr ?_),trivial,hp.2⟩
    refine ⟨(p.1,0),⟨hp.1,rfl⟩,?_⟩
    rw [Prod.dist_eq,max_lt_iff,dist_self,dist_zero_right,Real.norm_eq_abs,abs_lt]
    exact ⟨hδ,hp.2⟩
  let j (p : S) : e.source := ⟨p.val,hUS (hSU p.property)⟩
  have hJ : IsEmbedding j := (IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).mp IsEmbedding.subtypeVal
  let A (p : S) : L := ⟨e p.val,(hPhys p.val (hSU p.property).1).mpr p.property.1⟩
  have hA : IsEmbedding A := (IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).mp
    (e.isEmbedding_restrict.comp hJ)
  have hR : range A = (Subtype.val : L → Y) ⁻¹' (e '' U) := by
    ext y
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨p.val,hSU p.property,rfl⟩
    · rintro ⟨p,hp,he⟩
      have hpL : e p ∈ L := he.symm ▸ y.property
      have hpS : p ∈ S := ⟨(hPhys p hp.1).mp hpL,hp.2.2⟩
      exact ⟨⟨p,hpS⟩,Subtype.ext he⟩
  have hOA : IsOpenEmbedding A := ⟨hA,by
    rw [hR]
    exact (e.isOpen_image_of_subset_source hU hUS).preimage continuous_subtype_val⟩
  let T := ((Homeomorph.refl unitInterval).prodCongr (neat_strip_width_homeomorph δ hδ)).trans
    (Homeomorph.Set.prod unitInterval (Ioo (-δ) δ)).symm
  let E := A ∘ T
  refine ⟨E,hOA.comp T.isOpenEmbedding,?_,?_⟩
  · rintro _ ⟨p,rfl⟩
    have h := hW ⟨⟨(T p).val,(hSU (T p).property).1,rfl⟩,(A (T p)).property⟩
    obtain ⟨y,hy,he⟩ := h
    have he' : y = A (T p) := Subtype.ext he
    change A (T p) ∈ W
    rwa [← he']
  · intro t
    apply Subtype.ext
    change e (t.val,δ * 0) = (a t).val
    simpa using hCore t

end WP.Spectral.RelativeGeodesic
