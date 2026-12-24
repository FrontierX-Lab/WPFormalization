import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.ActualEdgeBands

/-! The actual compact central edge band meets precisely its original
zero section in the finite graph. The two open opposite sides are
therefore genuine ambient sides, with no other edge intruding. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Metric Topology
open scoped UpperHalfPlane MatrixGroups
universe u v

namespace WP.V5.Stage1.GeodesicNeighborhood

open WP.Critical.ShortConfiguration WP.Geometry.HyperbolicModel

/-- A strict central part of an original edge is isolated from all other
edges and from the two closed tails of the same literal edge. -/
theorem exists_open_edge_interval_isolation {X : Type u} [MetricSpace X]
    (N : EmbeddedNetwork.{u,v} X) (e : N.Edge) (l h : ℝ)
    (hl : N.start e < l) (hh : h < N.finish e) :
    ∃ U : Set X, IsOpen U ∧ N.curve e '' Ioo l h ⊆ U ∧
      U ∩ N.support ⊆ N.curve e '' Ioo l h := by
  classical
  let B (a : N.Edge) : Set ℝ := if a = e then
    Icc (N.start e) l ∪ Icc h (N.finish e) else Icc (N.start a) (N.finish a)
  let K := ⋃ a : N.Edge, N.curve a '' B a
  have hK : IsCompact K := by
    apply isCompact_iUnion
    intro a
    have hB : IsCompact (B a) := by
      dsimp only [B]
      split_ifs
      · exact isCompact_Icc.union isCompact_Icc
      · exact isCompact_Icc
    exact hB.image (N.lipschitz a).continuous
  refine ⟨Kᶜ,hK.isClosed.isOpen_compl,?_,?_⟩
  · rintro _ ⟨t,ht,rfl⟩ hHit
    have htIn : t ∈ Ioo (N.start e) (N.finish e) := ⟨hl.trans ht.1,ht.2.trans hh⟩
    obtain ⟨a,⟨s,hs,he⟩⟩ := mem_iUnion.mp hHit
    by_cases ha : a = e
    · subst a
      have hsB : s ∈ Icc (N.start e) l ∪ Icc h (N.finish e) := by simpa [B] using hs
      have hls : N.start e ≤ s := hsB.elim (fun q => q.1) (fun q => (htIn.1.trans ht.2).le.trans q.1)
      have hsh : s ≤ N.finish e := hsB.elim (fun q => q.2.trans (ht.1.trans htIn.2).le) (fun q => q.2)
      by_cases hFinish : s = N.finish e
      · have hVert : N.curve e t ∈ (N.vertices : Set X) := he ▸ hFinish.symm ▸ N.finish_vertex e
        exact disjoint_left.mp (N.interior_avoids e) ⟨t,htIn,rfl⟩ hVert
      · have hEq : s = t := N.interval_injective e ⟨hls,lt_of_le_of_ne hsh hFinish⟩
          ⟨htIn.1.le,htIn.2⟩ he
        exact (hEq ▸ hsB).elim (fun q => ht.1.not_ge q.2) (fun q => ht.2.not_ge q.1)
    · have hsB : s ∈ Icc (N.start a) (N.finish a) := by simpa [B,ha] using hs
      rcases eq_or_lt_of_le hsB.1 with h₀ | h₀
      · exact disjoint_left.mp (N.interior_avoids e) ⟨t,htIn,rfl⟩ (he ▸ h₀ ▸ N.start_vertex a)
      · rcases eq_or_lt_of_le hsB.2 with h₁ | h₁
        · exact disjoint_left.mp (N.interior_avoids e) ⟨t,htIn,rfl⟩ (he ▸ h₁.symm ▸ N.finish_vertex a)
        · exact disjoint_left.mp (N.interiors_disjoint e a (Ne.symm ha)) ⟨t,htIn,rfl⟩ ⟨s,⟨h₀,h₁⟩,he⟩
  · rintro x ⟨hxK,hxS⟩
    obtain ⟨a,⟨t,ht,rfl⟩⟩ := mem_iUnion.mp hxS
    by_cases ha : a = e
    · subst a
      refine ⟨t,⟨?_,?_⟩,rfl⟩
      · by_contra hn
        apply hxK
        exact mem_iUnion.mpr ⟨e,⟨t, by simp [B,ht.1,le_of_not_gt hn],rfl⟩⟩
      · by_contra hn
        apply hxK
        exact mem_iUnion.mpr ⟨e,⟨t, by simp [B,ht.2,le_of_not_gt hn],rfl⟩⟩
    · exact (hxK (mem_iUnion.mpr ⟨a,⟨t,by simpa [B,ha] using ht,rfl⟩⟩)).elim

/-- A middle compact edge segment has an actual thin Fermi chart in
which every graph point is exactly on the center line. -/
theorem exists_actual_clean_compact_edge_band {Γ : Subgroup SL(2, ℝ)}
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (N : EmbeddedNetwork.{0,0} (OrbitSurface Γ)) (hN : ProjectedGeodesicEdges Γ N)
    (e : N.Edge) (lo hi : ℝ) (hlo : N.start e < lo) (hhi : hi < N.finish e)
    (U : Set (OrbitSurface Γ)) (hU : IsOpen U) (hSub : N.curve e '' Icc lo hi ⊆ U) :
    ∃ (F : (ℝ × ℝ) ≃ₜ ℍ) (A : Set ℝ) (ε : ℝ),
      (∀ t, OrbitSurface.projection Γ (F (t,0)) = N.curve e t) ∧
      IsOpen A ∧ Icc lo hi ⊆ A ∧ 0 < ε ∧
      ((OrbitSurface.projection Γ) ∘ F) '' (A ×ˢ Ioo (-ε) ε) ⊆ U ∧
      InjOn ((OrbitSurface.projection Γ) ∘ F) (A ×ˢ Ioo (-ε) ε) ∧
      ∀ t ∈ A, ∀ s ∈ Ioo (-ε) ε,
        OrbitSurface.projection Γ (F (t,s)) ∈ N.support ↔ s = 0 := by
  let l := (N.start e + lo) / 2
  let h := (hi + N.finish e) / 2
  have hl : N.start e < l := by dsimp [l]; linarith
  have hh : h < N.finish e := by dsimp [h]; linarith
  have hlo' : l < lo := by dsimp [l]; linarith
  have hhi' : hi < h := by dsimp [h]; linarith
  obtain ⟨F,A,η,hF,hA,hAwide,hη,_,hInj⟩ := exists_original_compact_edge_band N hN e l h hl hh
    univ isOpen_univ (subset_univ _)
  obtain ⟨P,hP,hPI,hPS⟩ := exists_open_edge_interval_isolation N e l h hl hh
  let q : (ℝ × ℝ) → OrbitSurface Γ := OrbitSurface.projection Γ ∘ F
  have hq : Continuous q := (OrbitSurface.continuous_projection Γ).comp F.continuous
  let S := ((A ∩ Ioo l h) ×ˢ Ioo (-η) η) ∩ q ⁻¹' (P ∩ U)
  have hS : IsOpen S := ((hA.inter isOpen_Ioo).prod isOpen_Ioo).inter ((hP.inter hU).preimage hq)
  have hWide : Icc lo hi ×ˢ ({0} : Set ℝ) ⊆ S := by
    rintro ⟨t,s⟩ ⟨ht,hs⟩
    have hs₀ : s = 0 := hs
    subst s
    have ht' : t ∈ Ioo l h := ⟨hlo'.trans_le ht.1,ht.2.trans_lt hhi'⟩
    refine ⟨⟨⟨hAwide ⟨ht'.1.le,ht'.2.le⟩,ht'⟩,⟨neg_lt_zero.mpr hη,hη⟩⟩,?_⟩
    change OrbitSurface.projection Γ (F (t,0)) ∈ P ∩ U
    rw [hF]
    exact ⟨hPI (mem_image_of_mem _ ht'),hSub (mem_image_of_mem _ ht)⟩
  obtain ⟨B,T,hB,hT,hK,h0,hProd⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton hS hWide
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp (hT.mem_nhds (h0 (mem_singleton (0 : ℝ))))
  have hThin : Ioo (-ε) ε ⊆ T := by
    intro x hx
    apply hBall
    rw [mem_ball,Real.dist_eq,sub_zero,abs_lt]
    exact hx
  have hFull : B ×ˢ Ioo (-ε) ε ⊆ S := fun _ h => hProd ⟨h.1,hThin h.2⟩
  have hInitial : S ⊆ A ×ˢ Ioo (-η) η := fun _ p => ⟨p.1.1.1,p.1.2⟩
  refine ⟨F,B,ε,hF,hB,hK,hε,?_,hInj.mono (hFull.trans hInitial),?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact (hFull hx).2.2
  · intro t ht s hs
    constructor
    · intro he
      have hPS' : q (t,s) ∈ P ∩ N.support := ⟨(hFull ⟨ht,hs⟩).2.1,he⟩
      obtain ⟨w,hw,hw'⟩ := hPS hPS'
      have hwBand : (w,0) ∈ A ×ˢ Ioo (-η) η := ⟨hAwide ⟨hw.1.le,hw.2.le⟩,⟨neg_lt_zero.mpr hη,hη⟩⟩
      have he' : q (w,0) = q (t,s) := (hF w).trans hw'
      exact (congrArg Prod.snd (hInj hwBand (hInitial (hFull ⟨ht,hs⟩)) he')).symm
    · rintro rfl
      have htI := (hFull (show (t,0) ∈ B ×ˢ Ioo (-ε) ε from ⟨ht,hs⟩)).1.1.2
      rw [hF]
      exact mem_iUnion.mpr ⟨e,mem_image_of_mem _ ⟨(hl.trans htI.1).le,(htI.2.trans hh).le⟩⟩

end WP.V5.Stage1.GeodesicNeighborhood
