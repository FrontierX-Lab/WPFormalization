import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.DomainRegularPerimeter
import Mathlib.Analysis.Convex.Topology

/-! The one-sided local slices needed for the original boundary lift
follow from the literal signed boundary charts. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric
open scoped UpperHalfPlane MatrixGroups Topology Manifold

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel

private theorem actual_boundary_slice_from_chart
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] (D : Set (OrbitSurface Γ))
    (z : ℍ) (W : Set ℂ) (hW : IsOpen W) (hzW : (z : ℂ) ∈ W)
    (e : OpenPartialHomeomorph ℂ (ℝ × ℝ)) (he : (z : ℂ) ∈ e.source)
    (S : Set (ℝ × ℝ))
    (hSlice : ∀ r > 0, IsPreconnected (ball (e (z : ℂ)) r ∩ S))
    (hSign : ∀ w : ℍ, (w : ℂ) ∈ W → (OrbitSurface.projection Γ w ∈ D ↔ e (w : ℂ) ∈ S))
    (V₀ : Set (OrbitSurface Γ)) (hV₀ : V₀ ∈ 𝓝 (OrbitSurface.projection Γ z)) :
    ∃ V ∈ 𝓝 (OrbitSurface.projection Γ z), V ⊆ V₀ ∧ IsPreconnected (D ∩ V) := by
  let C := UpperHalfPlane.coe '' (UpperHalfPlane.coe ⁻¹' W ∩ OrbitSurface.projection Γ ⁻¹' V₀)
  have hC : C ∈ 𝓝 (z : ℂ) := UpperHalfPlane.isOpenEmbedding_coe.isOpenMap.image_mem_nhds
    (inter_mem (UpperHalfPlane.continuous_coe.continuousAt.preimage_mem_nhds (hW.mem_nhds hzW))
      ((OrbitSurface.continuous_projection Γ).continuousAt.preimage_mem_nhds hV₀))
  have hEt : e (z : ℂ) ∈ e.target := e.map_source he
  have hInv : ContinuousAt e.symm (e (z : ℂ)) := e.symm.continuousOn.continuousAt
    (e.open_target.mem_nhds hEt)
  have hCC : C ∈ 𝓝 (e.symm (e (z : ℂ))) := by rw [e.left_inv he]; exact hC
  obtain ⟨r,hr,hR⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (e.open_target.mem_nhds hEt) (hInv.preimage_mem_nhds hCC))
  let A := ball (e (z : ℂ)) r
  let P := UpperHalfPlane.coe ⁻¹' (e.symm '' A)
  let V := OrbitSurface.projection Γ '' P
  let γ (p : ℝ × ℝ) := UpperHalfPlane.ofComplex (e.symm p)
  let f := OrbitSurface.projection Γ ∘ γ
  have hA : A ⊆ e.target := fun _ h => (hR h).1
  have hC' (p : ℝ × ℝ) (hp : p ∈ A) :
      ∃ w : ℍ, ((w : ℂ) ∈ W ∧ OrbitSurface.projection Γ w ∈ V₀) ∧ (w : ℂ) = e.symm p :=
    (hR hp).2
  have hγ (p : ℝ × ℝ) (hp : p ∈ A) :
      (γ p : ℂ) = e.symm p ∧ (γ p : ℂ) ∈ W ∧ f p ∈ V₀ := by
    obtain ⟨w,hw,heq⟩ := hC' p hp
    have he' : γ p = w := by
      change UpperHalfPlane.ofComplex (e.symm p) = w
      rw [← heq]
      exact UpperHalfPlane.ofComplex_apply_of_im_pos w.im_pos
    refine ⟨?_, ?_, ?_⟩
    · rw [he', heq]
    · rw [he']
      exact hw.1
    · change OrbitSurface.projection Γ (γ p) ∈ V₀
      rw [he']
      exact hw.2
  have hCont : ContinuousOn f A := by
    intro p hp
    have hpos : 0 < (e.symm p).im := (congrArg Complex.im (hγ p hp).1) ▸ (γ p).im_pos
    exact ((OrbitSurface.continuous_projection Γ).continuousAt.comp
      ((UpperHalfPlane.contMDiffAt_ofComplex (n := (1 : ℕ)) hpos).continuousAt.comp
        (e.symm.continuousOn.continuousAt (e.open_target.mem_nhds (hA hp))))).continuousWithinAt
  have hSignA (p : ℝ × ℝ) (hp : p ∈ A) : f p ∈ D ↔ p ∈ S := by
    change OrbitSurface.projection Γ (γ p) ∈ D ↔ p ∈ S
    rw [hSign (γ p) (hγ p hp).2.1, (hγ p hp).1, e.right_inv (hA hp)]
  have hV : V = f '' A := by
    ext q
    constructor
    · rintro ⟨w, ⟨p,hp,hEq⟩, rfl⟩
      exact ⟨p,hp,congrArg (OrbitSurface.projection Γ)
        (UpperHalfPlane.coe_injective ((hγ p hp).1.trans hEq))⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨γ p, ⟨p,hp,(hγ p hp).1.symm⟩, rfl⟩
  have hO : IsOpen V := (OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap _
    ((e.isOpen_image_symm_of_subset_target isOpen_ball hA).preimage UpperHalfPlane.continuous_coe)
  have hzV : OrbitSurface.projection Γ z ∈ V :=
    ⟨z,⟨e (z : ℂ),mem_ball_self hr,e.left_inv he⟩,rfl⟩
  refine ⟨V, hO.mem_nhds hzV, ?_, ?_⟩
  · rw [hV]
    exact fun q ⟨p,hp,hpq⟩ => hpq ▸ (hγ p hp).2.2
  · have hDV : D ∩ V = f '' (A ∩ S) := by
      rw [hV]
      ext q
      constructor
      · rintro ⟨hq, p, hp, rfl⟩
        exact ⟨p,⟨hp,(hSignA p hp).mp hq⟩,rfl⟩
      · rintro ⟨p, ⟨hp, hps⟩, rfl⟩
        exact ⟨(hSignA p hp).mpr hps,⟨p,hp,rfl⟩⟩
    rw [hDV]
    exact (hSlice r hr).image _ (hCont.mono inter_subset_left)

/-- Ordinary smooth boundary supplies the actual local preconnected
one-sided slices required by the original-domain covering argument. -/
theorem actual_smooth_domain_preconnected_boundary_slices
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    (D : Set (OrbitSurface Γ)) (hSmooth : HasNativeSmoothBoundary Γ D) :
    ∀ q ∈ frontier D, ∀ V₀ ∈ 𝓝 q, ∃ V ∈ 𝓝 q, V ⊆ V₀ ∧ IsPreconnected (D ∩ V) := by
  intro q hq V₀ hV₀
  obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective Γ q
  obtain ⟨W,g,hW,hzW,hg,_,hNZ,hDef⟩ := hSmooth z hq
  have hDiff : ContDiffAt ℝ 1 g (z : ℂ) :=
    (hg.contDiffAt (hW.mem_nhds hzW)).of_le (by norm_num)
  obtain ⟨e,he,hFirst,_⟩ := exists_real_regular_level_chart g z hDiff hNZ
  let S : Set (ℝ × ℝ) := Prod.fst ⁻¹' Ioi (0 : ℝ)
  have hS : Convex ℝ S := (convex_Ioi (0 : ℝ)).linear_preimage (LinearMap.fst ℝ ℝ ℝ)
  apply actual_boundary_slice_from_chart Γ D z W hW hzW e he S _ _ V₀ hV₀
  · intro r _
    exact ((convex_ball _ _).inter hS).isPreconnected
  · intro w hw
    change OrbitSurface.projection Γ w ∈ D ↔ 0 < (e (w : ℂ)).1
    rw [hFirst]
    exact hDef w hw


/-- Two smooth original boundaries meet transversely when their genuine
signed local defining functions have linearly independent derivatives. -/
def NativeBoundariesTransverse (Γ : Subgroup SL(2, ℝ)) (D K : Set (OrbitSurface Γ)) : Prop :=
  ∀ z : ℍ, OrbitSurface.projection Γ z ∈ frontier D →
    OrbitSurface.projection Γ z ∈ frontier K →
    ∃ (W : Set ℂ) (a b : ℂ → ℝ),
      IsOpen W ∧ (z : ℂ) ∈ W ∧ a (z : ℂ) = 0 ∧ b (z : ℂ) = 0 ∧
      ContDiffAt ℝ 1 a (z : ℂ) ∧ ContDiffAt ℝ 1 b (z : ℂ) ∧
      Function.Injective ((fderiv ℝ a (z : ℂ)).prod (fderiv ℝ b (z : ℂ))) ∧
      (∀ w : ℍ, (w : ℂ) ∈ W → (OrbitSurface.projection Γ w ∈ D ↔ 0 < a (w : ℂ))) ∧
      (∀ w : ℍ, (w : ℂ) ∈ W → (OrbitSurface.projection Γ w ∈ K ↔ 0 < b (w : ℂ)))

private theorem positive_coordinate_union_slice_preconnected (r : ℝ) (hr : 0 < r) :
    IsPreconnected (ball ((0,0) : ℝ × ℝ) r ∩ {p : ℝ × ℝ | 0 < p.1 ∨ 0 < p.2}) := by
  let A := ball ((0,0) : ℝ × ℝ) r
  let B : Set (ℝ × ℝ) := Prod.fst ⁻¹' Ioi (0 : ℝ)
  let C : Set (ℝ × ℝ) := Prod.snd ⁻¹' Ioi (0 : ℝ)
  have hB : Convex ℝ B := (convex_Ioi (0 : ℝ)).linear_preimage (LinearMap.fst ℝ ℝ ℝ)
  have hC : Convex ℝ C := (convex_Ioi (0 : ℝ)).linear_preimage (LinearMap.snd ℝ ℝ ℝ)
  have hAB : IsPreconnected (A ∩ B) := ((convex_ball _ _).inter hB).isPreconnected
  have hAC : IsPreconnected (A ∩ C) := ((convex_ball _ _).inter hC).isPreconnected
  have hpt : (r/2, r/2) ∈ A := by
    change dist (r/2, r/2) ((0,0) : ℝ × ℝ) < r
    rw [Prod.dist_eq, max_self, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  have hN : ((A ∩ B) ∩ (A ∩ C)).Nonempty :=
    ⟨(r/2,r/2),⟨hpt, half_pos hr⟩,⟨hpt, half_pos hr⟩⟩
  change IsPreconnected (A ∩ (B ∪ C))
  rw [inter_union_distrib_left]
  exact IsPreconnected.union' hN hAB hAC

private theorem boundary_slice_away_from_other_closure
    {X : Type*} [TopologicalSpace X] (D K : Set X)
    (q : X) (hq : q ∉ closure K)
    (hD : ∀ V₀ ∈ 𝓝 q, ∃ V ∈ 𝓝 q, V ⊆ V₀ ∧ IsPreconnected (D ∩ V))
    (V₀ : Set X) (hV₀ : V₀ ∈ 𝓝 q) :
    ∃ V ∈ 𝓝 q, V ⊆ V₀ ∧ IsPreconnected ((D ∪ K) ∩ V) := by
  obtain ⟨V,hV,hSub,hConn⟩ := hD (V₀ ∩ (closure K)ᶜ)
    (inter_mem hV₀ (isClosed_closure.isOpen_compl.mem_nhds hq))
  have hEmpty : K ∩ V = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun p hp =>
    (hSub hp.2).2 (subset_closure hp.1)
  exact ⟨V,hV,hSub.trans inter_subset_left, by rwa [union_inter_distrib_right, hEmpty, union_empty]⟩

/-- Transverse original boundary unions already have the one-sided slices
required for the anchored hull lift. Near a crossing the original domain
is the union of the two positive half-squares in one actual quotient chart. -/
theorem actual_transverse_domain_union_preconnected_boundary_slices
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    (D K : Set (OrbitSurface Γ)) (hD : IsOpen D) (hK : IsOpen K)
    (hDSmooth : HasNativeSmoothBoundary Γ D) (hKSmooth : HasNativeSmoothBoundary Γ K)
    (hCross : NativeBoundariesTransverse Γ D K) :
    ∀ q ∈ frontier (D ∪ K), ∀ V₀ ∈ 𝓝 q,
      ∃ V ∈ 𝓝 q, V ⊆ V₀ ∧ IsPreconnected ((D ∪ K) ∩ V) := by
  intro q hq V₀ hV₀
  have hn : q ∉ D ∪ K := by
    rw [(hD.union hK).frontier_eq] at hq
    exact hq.2
  have hFront : q ∈ frontier D ∨ q ∈ frontier K := by
    rcases frontier_union_subset D K hq with hh | hh
    · exact Or.inl hh.1
    · exact Or.inr hh.2
  by_cases hqD : q ∈ frontier D
  · by_cases hqK : q ∈ frontier K
    · obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective Γ q
      obtain ⟨W,a,b,hW,hzW,hA,hB,hAd,hBd,hInj,hDefA,hDefB⟩ := hCross z hqD hqK
      obtain ⟨e,he,hE,_⟩ := exists_real_regular_pair_chart a b z hAd hBd hInj
      have hz : e (z : ℂ) = (0,0) := by rw [hE,hA,hB]
      let S := {p : ℝ × ℝ | 0 < p.1 ∨ 0 < p.2}
      apply actual_boundary_slice_from_chart Γ (D ∪ K) z W hW hzW e he S _ _ V₀ hV₀
      · intro r hr
        rw [hz]
        exact positive_coordinate_union_slice_preconnected r hr
      · intro w hw
        change (OrbitSurface.projection Γ w ∈ D ∨ OrbitSurface.projection Γ w ∈ K) ↔
          0 < (e (w : ℂ)).1 ∨ 0 < (e (w : ℂ)).2
        rw [hE, hDefA w hw, hDefB w hw]
    · have hnK : q ∉ closure K := fun hk => hqK (hK.frontier_eq ▸ ⟨hk,fun h => hn (Or.inr h)⟩)
      exact boundary_slice_away_from_other_closure D K q hnK
        (actual_smooth_domain_preconnected_boundary_slices Γ D hDSmooth q hqD) V₀ hV₀
  · have hqK := hFront.resolve_left hqD
    have hnD : q ∉ closure D := fun hd => hqD (hD.frontier_eq ▸ ⟨hd,fun h => hn (Or.inl h)⟩)
    rw [union_comm]
    exact boundary_slice_away_from_other_closure K D q hnD
      (actual_smooth_domain_preconnected_boundary_slices Γ K hKSmooth q hqK) V₀ hV₀

end WP.V5.Local.ConformalWitness.AnchoredHull
