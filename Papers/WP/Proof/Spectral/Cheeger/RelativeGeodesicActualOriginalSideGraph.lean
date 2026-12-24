import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicOriginalContourGraphSheet
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicOrientedGraphStokes
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicSeparatedCutReturn

/-! Exact local signed coordinates of the original cut side and its
actual finite embedded frontier. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
open Filter Function Set
open scoped ContDiff MatrixGroups Topology UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain
open WP.External.ShortLoopStraighteningGeometry

namespace WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {C : Set ℍ}

private theorem graph_level_contDiff_regular (e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ))
    (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) :
    let G (w : ℝ × ℝ) := (e w).2 - g (e w).1
    ContDiff ℝ ∞ G ∧ ∀ w, fderiv ℝ G w ≠ 0 := by
  let G (w : ℝ × ℝ) := (e w).2 - g (e w).1
  let e₁ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp e.toContinuousLinearMap
  let e₂ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp e.toContinuousLinearMap
  have hG : ContDiff ℝ ∞ G := e₂.contDiff.sub (hg.comp e₁.contDiff)
  refine ⟨hG,fun w h => ?_⟩
  let v := e.symm (0,1)
  have h₁ : e₁ v = 0 := by
    change (e (e.symm (0,1))).1 = 0
    rw [e.apply_symm_apply]
  have h₂ : e₂ v = 1 := by
    change (e (e.symm (0,1))).2 = 1
    rw [e.apply_symm_apply]
  have hD := e₂.hasFDerivAt.sub (((hg.differentiable (by simp) (e₁ w)).hasFDerivAt).comp w e₁.hasFDerivAt)
  change HasFDerivAt G _ w at hD
  have he : fderiv ℝ G w v = 1 := by
    rw [hD.fderiv]
    change e₂ v - fderiv ℝ g (e₁ w) (e₁ v) = 1
    rw [h₁,h₂,map_zero,sub_zero]
  rw [h,zero_apply] at he
  exact zero_ne_one he

/-- At every point of the physical interior, the actual lifted original
side has a smooth signed equation. At the genuine original frontier the
equation is regular, and it vanishes exactly on that frontier. -/
theorem actual_original_side_has_local_regular_signed_level
    {n : ℕ} (D : Set (Space Γ C)) (f : Fin n → ClosedLoop (Space Γ C))
    (hD : IsOpen D) (hReg : interior (closure D) = D)
    (hF : ∀ i, (f i).Simple ∧ smoothClosedLoop Γ C (f i) ∧ (f i).trace ⊆ relativeInterior Γ C)
    (hDis : Pairwise (fun i j => Disjoint (f i).trace (f j).trace))
    (hFront : frontier D = ⋃ i, (f i).trace) :
    let φ := OrbitSurface.projection Γ ∘ originalLogHeightChart.symm
    let V := φ ⁻¹' interior (imageDomain Γ C)
    let D₀ := φ ⁻¹' interior (closure ((Subtype.val : Space Γ C → OrbitSurface Γ) '' D))
    ∀ p ∈ V, ∃ (W : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℝ),
      IsOpen W ∧ p ∈ W ∧ W ⊆ V ∧ ContDiff ℝ ∞ u ∧
      ∀ w ∈ W, (0 < u w ↔ w ∈ D₀) ∧ (u w = 0 ↔ w ∈ frontier D₀) ∧
        (w ∈ frontier D₀ → fderiv ℝ u w ≠ 0) := by
  let π := OrbitSurface.projection Γ
  let Q := originalLogHeightChart.symm
  let φ := π ∘ Q
  let J := interior (imageDomain Γ C)
  let V := φ ⁻¹' J
  let E := interior (closure ((Subtype.val : Space Γ C → OrbitSurface Γ) '' D))
  let D₀ := φ ⁻¹' E
  have hφ : Continuous φ := (OrbitSurface.continuous_projection Γ).comp Q.continuous
  have hφO : IsOpenMap φ := (OrbitSurface.projection_isCoveringMap Γ).isOpenMap.comp Q.isOpenMap
  have hV : IsOpen V := isOpen_interior.preimage hφ
  obtain ⟨hE,hEreg,hLocal⟩ := regular_relative_side_ambient_interior (imageDomain Γ C) D hD hReg
  change IsOpen E at hE
  change interior (closure E) = E at hEreg
  obtain ⟨hD₀,hD₀reg,hF₀⟩ := regular_open_pullback_frontier φ hφ hφO E hE hEreg
  change IsOpen D₀ at hD₀
  change interior (closure D₀) = D₀ at hD₀reg
  change frontier D₀ = φ ⁻¹' frontier E at hF₀
  have hBase (w : ℝ × ℝ) (hw : w ∈ V) : w ∈ frontier D₀ ↔
      (⟨φ w,interior_subset hw⟩ : Space Γ C) ∈ frontier D := by
    rw [hF₀,mem_preimage]
    exact (hLocal (⟨φ w,interior_subset hw⟩ : Space Γ C) hw).2
  change ∀ p ∈ V, ∃ (W : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℝ),
    IsOpen W ∧ p ∈ W ∧ W ⊆ V ∧ ContDiff ℝ ∞ u ∧
    ∀ w ∈ W, (0 < u w ↔ w ∈ D₀) ∧ (u w = 0 ↔ w ∈ frontier D₀) ∧
      (w ∈ frontier D₀ → fderiv ℝ u w ≠ 0)
  intro p hp
  by_cases hpF : p ∈ frontier D₀
  · let z : Space Γ C := ⟨φ p,interior_subset hp⟩
    have hzF : z ∈ frontier D := (hBase p hp).mp hpF
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hFront ▸ hzF)
    obtain ⟨s,hs⟩ := hi
    have hi' : z ∈ (f i).trace := ⟨s,hs⟩
    obtain ⟨q₀,δ,hq₀,hq₀Reg,hq₀Proj,hq₀Deck⟩ :=
      smoothClosedLoop_exists_smooth_regular_deck_lift Γ (f i) (hF i).2.1
    have he : π (q₀ s.val) = π (Q p) := (hq₀Proj s).trans (congrArg Subtype.val hs)
    obtain ⟨a,ha⟩ := (OrbitSurface.projection_eq_iff Γ (q₀ s.val) (Q p)).mp he
    let q (t : ℝ) := a • q₀ t
    obtain ⟨hq,hqReg⟩ := contDiff_regular_actual_mobius_lift (a : SL(2, ℝ)) q₀ hq₀ hq₀Reg
    have hqProj₀ (t : ℝ) : π (q t) = π (q₀ t) := OrbitSurface.projection_smul Γ a (q₀ t)
    have hqProj (t : unitInterval) : π (q t.val) = ((f i).map t).val :=
      (hqProj₀ _).trans (hq₀Proj t)
    have hPer : Periodic (π ∘ q) 1 := by
      intro t
      change π (q (t+1)) = π (q t)
      rw [hqProj₀,hqProj₀,hq₀Deck]
      exact OrbitSurface.projection_smul Γ δ (q₀ t)
    let Exc := ⋃ j : {j : Fin n // j ≠ i}, Subtype.val '' (f j.val).trace
    let O := J \ Exc
    have hClosed (j : {j : Fin n // j ≠ i}) : IsClosed (Subtype.val '' (f j.val).trace) := by
      change IsClosed (Subtype.val '' range (f j.val).map)
      rw [← range_comp]
      exact (isCompact_range (continuous_subtype_val.comp (f j.val).map.continuous)).isClosed
    have hO : IsOpen O := isOpen_interior.sdiff (isClosed_iUnion_of_finite hClosed)
    have hNotExc : π (Q p) ∉ Exc := by
      intro hx
      obtain ⟨j,y,hy,he⟩ := mem_iUnion.mp hx
      have hyz : y = z := Subtype.ext he
      exact Set.disjoint_left.mp (hDis j.property.symm) hi' (hyz ▸ hy)
    have hqO : π (q s.val) ∈ O := by
      change π (a • q₀ s.val) ∈ O
      rw [ha]
      exact ⟨hp,hNotExc⟩
    obtain ⟨e,g,_,U,hU,hqU,_,hUO,hg,_,_,_,_,hGraph⟩ :=
      original_periodic_contour_log_height_graph_sheet (f i) (hF i).1 q hq hqProj hPer s.val
        (hqReg s.val) O hO hqO
    let eH := e.toHomeomorph
    let Ω := (eH ∘ originalLogHeightChart) '' U
    let D₁ := eH.symm ⁻¹' D₀
    have hΩ : IsOpen Ω := (eH.isOpenMap.comp originalLogHeightChart.isOpenMap) _ hU
    have hpΩ : eH p ∈ Ω := by
      refine ⟨q s.val,hqU,?_⟩
      change eH (originalLogHeightChart (a • q₀ s.val)) = eH p
      rw [ha,originalLogHeightChart.apply_symm_apply]
    obtain ⟨hD₁,hD₁reg,hD₁front⟩ := regular_open_pullback_frontier eH.symm
      eH.symm.continuous eH.symm.isOpenMap D₀ hD₀ hD₀reg
    change frontier D₁ = eH.symm ⁻¹' frontier D₀ at hD₁front
    have hΩV : ∀ w ∈ Ω, eH.symm w ∈ V := by
      rintro w ⟨u,hu,rfl⟩
      change φ (eH.symm (eH (originalLogHeightChart u))) ∈ J
      rw [eH.symm_apply_apply]
      change π (Q (originalLogHeightChart u)) ∈ J
      rw [originalLogHeightChart.symm_apply_apply]
      exact (hUO ⟨u,hu,rfl⟩).1
    have hΩGraph (w : ℝ × ℝ) (hw : w ∈ Ω) :
        w ∈ frontier D₁ ↔ w.2 = g w.1 := by
      obtain ⟨u,hu,rfl⟩ := hw
      let w := originalLogHeightChart u
      let u₀ : Space Γ C := ⟨π u,interior_subset (hUO ⟨u,hu,rfl⟩).1⟩
      have hφu : φ w = π u := congrArg π (originalLogHeightChart.symm_apply_apply u)
      have hW : w ∈ V := by
        change φ w ∈ J
        rw [hφu]
        exact (hUO ⟨u,hu,rfl⟩).1
      have hUFront : u₀ ∈ frontier D ↔ π u ∈ Subtype.val '' (f i).trace := by
        rw [hFront]
        constructor
        · intro h
          obtain ⟨j,hj⟩ := mem_iUnion.mp h
          by_cases hji : j = i
          · exact ⟨u₀,hji ▸ hj,rfl⟩
          · exact ((hUO ⟨u,hu,rfl⟩).2 (mem_iUnion.mpr ⟨⟨j,hji⟩,u₀,hj,rfl⟩)).elim
        · rintro ⟨y,hy,hyU⟩
          have he : y = u₀ := Subtype.ext hyU
          exact mem_iUnion.mpr ⟨i,he ▸ hy⟩
      change eH w ∈ frontier D₁ ↔ (e w).2 = g (e w).1
      rw [hD₁front,mem_preimage,eH.symm_apply_apply]
      have hEq : (⟨φ w,interior_subset hW⟩ : Space Γ C) = u₀ := Subtype.ext hφu
      rw [hBase w hW,hEq,hUFront]
      exact hGraph u hu
    have hzGraph : (eH p).2 = g (eH p).1 := (hΩGraph (eH p) hpΩ).mp
      (by rw [hD₁front,mem_preimage,eH.symm_apply_apply]; exact hpF)
    obtain ⟨R,hR,hpR,hRΩ,hSide⟩ := regular_open_cut_agrees_with_original_local_graph_side
      D₁ Ω hD₁ hD₁reg hΩ g hg.continuous (eH p) hpΩ hzGraph hΩGraph
    let W := eH ⁻¹' R
    let G (w : ℝ × ℝ) := (e w).2 - g (e w).1
    obtain ⟨hGS,hGN⟩ := graph_level_contDiff_regular e g hg
    have hWO : IsOpen W := hR.preimage eH.continuous
    have hWV : W ⊆ V := by
      intro w hw
      exact (eH.symm_apply_apply w) ▸ hΩV (eH w) (hRΩ hw)
    have hZero (w : ℝ × ℝ) (hw : w ∈ W) : G w = 0 ↔ w ∈ frontier D₀ := by
      have h := hΩGraph (eH w) (hRΩ hw)
      rw [hD₁front,mem_preimage,eH.symm_apply_apply] at h
      exact sub_eq_zero.trans h.symm
    have hDCon (w : ℝ × ℝ) : eH w ∈ D₁ ↔ w ∈ D₀ := by
      change eH.symm (eH w) ∈ D₀ ↔ w ∈ D₀
      rw [eH.symm_apply_apply]
    rcases hSide with hUp | hDown
    · refine ⟨W,G,hWO,hpR,hWV,hGS,fun w hw => ⟨?_,hZero w hw,fun _ => hGN w⟩⟩
      exact sub_pos.trans ((hUp (eH w) hw).symm.trans (hDCon w))
    · refine ⟨W,-G,hWO,hpR,hWV,hGS.neg,fun w hw => ⟨?_,?_,?_⟩⟩
      · change 0 < -(G w) ↔ w ∈ D₀
        rw [neg_pos,show G w < 0 ↔ (e w).2 < g (e w).1 from sub_neg]
        exact (hDown (eH w) hw).symm.trans (hDCon w)
      · exact neg_eq_zero.trans (hZero w hw)
      · intro _
        rw [fderiv_neg]
        exact neg_ne_zero.mpr (hGN w)
  · by_cases hpD : p ∈ D₀
    · let W := V ∩ D₀
      refine ⟨W,fun _ => 1,hV.inter hD₀,⟨hp,hpD⟩,inter_subset_left,contDiff_const,?_⟩
      intro w hw
      have hwN : w ∉ frontier D₀ := by
        rw [frontier,hD₀.interior_eq]
        exact fun h => h.2 hw.2
      simp [hw.2,hwN]
    · have hpc : p ∉ closure D₀ := by
        rw [frontier,hD₀.interior_eq] at hpF
        exact fun h => hpF ⟨h,hpD⟩
      let W := V ∩ (closure D₀)ᶜ
      refine ⟨W,fun _ => -1,hV.inter isClosed_closure.isOpen_compl,⟨hp,hpc⟩,inter_subset_left,contDiff_const,?_⟩
      intro w hw
      have hwD : w ∉ D₀ := fun h => hw.2 (subset_closure h)
      have hwF : w ∉ frontier D₀ := fun h => hw.2 (frontier_subset_closure h)
      simp [hwD,hwF]

end WP.Spectral.RelativeGeodesic
