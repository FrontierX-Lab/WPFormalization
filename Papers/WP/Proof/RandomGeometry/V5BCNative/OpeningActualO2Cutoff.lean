import Papers.WP.Proof.RandomGeometry.V5BCNative.OpeningExactRetainedArea
import Papers.WP.Proof.Geometry.CuspOpeningCutoffAssembly

/-! Appendix O.2 on the actual opened quotient. The native cover,
all fibre equalities, weak pasting, and the two budgets concern the
same original and opened samples. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups Classical Topology ENNReal

namespace WP.V5.Brownian.BC.OpeningHead

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.V5.Brownian.BC.Geometry WP.V5.Brownian.BC.Common WP.V5.CuspOpening
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Stage1.FiniteCutPantsModel WP.V5.Spectral.NativeCorePI1Proof
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.V5.Spectral.PlanarCutoffs

private theorem high_opening_chamber_in_physical_chamber {t : FiniteTree}
    (D : DevelopingAtlas (.inl t)) {d Y : ℝ} (hY : 1 < Y) :
    openingHighChamber d Y ⊆ openingPhysicalChamber D d := by
  intro z hz
  apply (mem_openingPhysicalChamber_iff D d z).mpr
  intro v s he
  by_cases hv : v.val = rootVertex _
  · rw [openingFoldExterior,ite_eq_left hv] at he
    cases s
    · have hl : 0 ≤ d*(z.re^2+z.im^2)+z.re := hz.2.2
      exact (not_lt_of_ge hl) he
    · exact (not_lt_of_ge hz.2.1) he
  · have hOld := (opening_other_exterior_under_old_root D d hv s he).1
    have h01 : z.re ∈ Ioo (0:ℝ) 1 := by
      constructor
      · exact (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos z.im_pos)).trans hOld
      · by_contra! h
        have hMul := mul_nonneg (show 0 ≤ z.re by linarith only [h])
          (sub_nonneg.mpr h)
        nlinarith only [hOld,hMul,sq_nonneg z.im]
    have hIm := hY.trans hz.1
    have hSq := (sq_lt_sq₀ (by norm_num : (0:ℝ) ≤ 1) z.im_pos.le).mpr hIm
    nlinarith only [hSq,h01.2,hOld,sq_nonneg z.re]

private theorem actual_opening_chamber_cutoff_eq_one_of_height (Δ : Subgroup SL(2,ℝ))
    (φ : OrbitSurface Δ → ℝ) {d Y : ℝ}
    (hAll : ∀ y ≥ Y, ∀ (hy : 0 < y) (x : ℝ),
      φ (OrbitSurface.projection Δ (openingRailPoint x y hy)) = 1)
    {z : ℍ} (hz : Y ≤ z.im) : actualOpeningChamberCutoff Δ φ d Y z = 1 := by
  unfold actualOpeningChamberCutoff normalizedOpeningLeafCutoff
  split_ifs with h hX
  · rw [old_opening_plane_lift_projection]
    exact hAll z.im hz z.im_pos z.re
  · exact ite_eq_left hz
  · rfl

/-- A real weak H¹ cutoff on the projected actual convex core. Its
square-integrable derivative is represented in the complete lift. -/
def HasLiftedOpeningH1Cutoff (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] (a E : ℝ≥0∞) : Prop :=
  let K := OrbitSurface.projection l.group '' CoreCover.coreDomain Γ.val.group
  ∃ (ψ : OrbitSurface l.group → ℝ) (gx gy : Plane → ℂ),
    Continuous ψ ∧ LocallyLipschitzOn upperPlane (originalRealLift l.group ψ) ∧
    (∀ q, ψ q ∈ Icc (0:ℝ) 1) ∧
    (∃ W : Set (OrbitSurface l.group), IsOpen W ∧ frontier K ⊆ W ∧ EqOn ψ 1 W) ∧
    MemLp (fun q => (ψ q:ℂ)) 2 ((OrbitSurface.area l.group).restrict K) ∧
    IsWeakGradient l.group (fun q => (ψ q:ℂ)) gx gy ∧
    OrbitSurface.area l.group (K ∩ Function.support ψ) ≤ a ∧ gradientEnergy l.group gx gy ≤ E

/-- The original deterministic O.2 cutoff follows on every actual
degree-one opening with the prescribed smallness. The core restriction has square-integrable function and weak
derivatives; the exact old tip pays for all of the gained support area. -/
theorem original_actual_finite_degree_one_opening_h1_cutoff_nonincreasing_area :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ (t : StrictFiniteTree 0) (R : FiniteRealization t.val)
      {L Y : ℝ} (hL : 0 < L), 1 < Y → L*Y ≤ ε →
      let Δ := R.cusps.lift.group
      letI := R.cusps.discrete
      letI := R.cusps.free
      ∀ (φ : OrbitSurface Δ → ℝ) (M : NNReal), LipschitzWith M φ →
        (∀ q, φ q ∈ Icc (0:ℝ) 1) →
        (∀ y ≥ Y, ∀ (hy : 0 < y) (x : ℝ),
          φ (OrbitSurface.projection Δ (openingRailPoint x y hy)) = 1) →
        let Γ := openingFoldSurfaceGroup R.geometry.atlas (openingStrength L) (openingStrength_pos hL).le
        let l := openingFoldCoherentLift R.geometry.atlas (openingStrength L) (openingStrength_pos hL).le
        letI := native_free_of_torsionFree _ Γ.property.2
        letI := lift_discrete (Deck Γ) l
        letI := lift_free (Deck Γ) l
        HasLiftedOpeningH1Cutoff Γ l
          (OrbitSurface.area Δ (Function.support φ))
          (weakEnergy Δ (fun q => (φ q:ℂ))+ENNReal.ofReal (C*(M:ℝ)^2*L^2*Y)) := by
  obtain ⟨ε₀,C,hε₀,hC,hAssemble⟩ := original_opening_cutoff_from_common_tiles
  obtain ⟨ε₁,C₁,hε₁,hC₁,hGeom⟩ := opening_local_smallness_at_physical_length
  refine ⟨min ε₀ ε₁,C,lt_min hε₀ hε₁,hC,?_⟩
  intro t R L Y hL hY hSmall
  let Δ := R.cusps.lift.group
  let : DiscreteTopology Δ := R.cusps.discrete
  let : IsCancelSMul Δ ℍ := R.cusps.free
  dsimp only
  intro φ M hφ hRange hAll
  let d := openingStrength L
  have hd : 0 < d := openingStrength_pos hL
  have hY₀ : 0 < Y := zero_lt_one.trans hY
  obtain ⟨_,_,_,hDR,hYrib,_⟩ := hGeom L hL Y hY (hSmall.trans (min_le_right _ _))
  change d*openingAxisRadius d ≤ 1/4 at hDR
  change Y < openingRibHeight d at hYrib
  let D := R.geometry.atlas
  let Γ := openingFoldSurfaceGroup D d hd.le
  let l := openingFoldCoherentLift D d hd.le
  let : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree _ Γ.property.2
  let : DiscreteTopology l.group := lift_discrete (Deck Γ) l
  let : IsCancelSMul l.group ℍ := lift_free (Deck Γ) l
  let K₀ := CoreCover.coreDomain (Deck Γ)
  let π := OrbitSurface.projection l.group
  let K := π '' K₀
  let B := frontier K
  let J := l.group × ActualOpeningPiece
  let Base := actualOpeningBaseTile D d
  let baseValue := actualOpeningBaseValue Δ φ d Y
  let tile := openingDeckTile l.group Base
  let f := openingDeckValue l.group baseValue
  let hCov := actual_opening_deck_tiles_cover t R hd
  let hAgree := actual_opening_deck_values_agree t R φ hd hDR hY₀ hYrib hAll
  let hMove := opening_deck_tile_translate l.group Base baseValue
  let F := openingPastedLift tile f hCov
  let hOldTrace (y : ℝ) (hy : Y ≤ y) := hAll y hy (hY₀.trans_le hy) 0
  have hTrace (y : ℝ) (hy : Y ≤ y) : logOpeningTrace (oldQuotientRailTrace Δ φ) y = 1 := by
    rw [oldQuotientRailTrace_left Δ φ (hY₀.trans_le hy)]
    exact hOldTrace y hy
  have hLocal := opening_deck_tiles_compact_local l.group Base baseValue (fun _ => isClosed_closure)
    hCov (actual_opening_deck_tiles_finite_on_compact t R hd)
    (actual_opening_base_values_compact_lipschitz D Δ φ hφ hd hDR hTrace)
  have hValues := opening_deck_value_range l.group Base baseValue
    (actual_opening_base_values_range D Δ φ hd hDR hRange)
  have hEval (z w : ℍ) (hw : w ∈ openingPhysicalChamber D d) (he : π z = π w) :
      F (openingPlaneCoords z) = actualOpeningChamberCutoff Δ φ d Y w := by
    obtain ⟨i,hi⟩ := hCov (z.re,z.im) z.im_pos
    change openingPastedLift tile f hCov (z.re,z.im) = _
    rw [opening_pasted_lift_on_tile tile f hCov hAgree z.im_pos hi]
    exact actual_opening_deck_value_eq_projected_chamber R φ hd hDR hY₀ hYrib hAll i z w hi hw he
  have hInv := lift_core_invariant Γ l
  have hClosed := CoreCover.coreDomain_closed (Deck Γ)
  have hKF : OrbitSurface.area l.group K < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    change OrbitSurface.area l.group (OrbitSurface.projection l.group '' CoreCover.coreDomain Γ.val.group) ≠ ⊤
    rw [←lifted_core_area_eq Γ l]
    exact (actual_opening_fold_finite_regular_core R d hd.le).2.2.1
  let U := π ⁻¹' interior (π '' openingHighChamber d Y)
  have hU : IsOpen U := isOpen_interior.preimage (OrbitSurface.continuous_projection l.group)
  have hBU : B ⊆ π '' U := by
    intro q hq
    obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective l.group q
    refine ⟨z,?_,rfl⟩
    apply actual_opened_boundary_interior_projected_high_chamber t R hd hYrib
    refine ⟨z,?_,rfl⟩
    change z ∈ π ⁻¹' frontier (imageDomain l.group K₀) at hq
    rwa [preimage_frontier l.group K₀ hInv] at hq
  have hPlateau (z : ℍ) (hz : z ∈ U) (i : J) (hi : (z.re,z.im) ∈ tile i) :
      f i (z.re,z.im) = 1 := by
    change π z ∈ interior (π '' openingHighChamber d Y) at hz
    obtain ⟨w,hw,he⟩ := interior_subset hz
    have hwP := high_opening_chamber_in_physical_chamber D hY hw
    exact (actual_opening_deck_value_eq_projected_chamber R φ hd hDR hY₀ hYrib hAll
      i z w hi hwP he.symm).trans (actual_opening_chamber_cutoff_eq_one_of_height Δ φ hAll hw.1.le)
  let S₀ := actualOpeningOldInterior D d
  let S : Unit → Set ℍ := fun _ => S₀
  let A : Unit → SL(2,ℝ) := fun _ => 1
  let O : Unit → Set Plane := fun _ => openingPlaneCoords '' S₀
  let E : Set Plane := openingPlaneCoords '' K₀ᶜ
  have hOpenO (i : Unit) : IsOpen (O i) := openingPlaneCoords_isOpenEmbedding.isOpenMap _ isOpen_interior
  have hUpO (i : Unit) : O i ⊆ upperPlane := by
    rintro _ ⟨z,_,rfl⟩
    exact z.im_pos
  have hOpenE : IsOpen E := openingPlaneCoords_isOpenEmbedding.isOpenMap _ hClosed.isOpen_compl
  have hUpE : E ⊆ upperPlane := by
    rintro _ ⟨z,_,rfl⟩
    exact z.im_pos
  have hQ := actual_opening_old_interior_consumes_one_copy R hd
  have hA : ∀ i : Unit, (fun z : ℍ => A i • z) '' S i = S₀ := by
    intro i
    change (fun z : ℍ => (1:SL(2,ℝ)) • z) '' S₀ = S₀
    simp
  have hPair : Pairwise (fun i j : Unit => Disjoint
      (OrbitSurface.projection Δ '' S i) (OrbitSurface.projection Δ '' S j)) :=
    fun i j h => (h (Subsingleton.elim i j)).elim
  have hSame (i : Unit) : EqOn (planeLift Δ (fun q => (φ q:ℂ)) ∘ moebiusPlane (A i)⁻¹)
      (fun p => (F p:ℂ)) (framedOpenSet (A i) (O i)) := by
    intro p hp
    let z : ℍ := ⟨⟨p.1,p.2⟩,hp.1⟩
    have hM : moebiusPlane (A i)⁻¹ (z.re,z.im) = (z.re,z.im) := by
      change moebiusPlane (1:SL(2,ℝ))⁻¹ (z.re,z.im) = _
      rw [moebiusPlane_actual,inv_one,one_smul]
    have hpO := hp.2
    change moebiusPlane (A i)⁻¹ (z.re,z.im) ∈ O i at hpO
    rw [hM] at hpO
    obtain ⟨w,hw,he⟩ := hpO
    have hzS : z ∈ S₀ := openingPlaneCoords_isOpenEmbedding.injective he ▸ hw
    have hOld : z ∈ actualOpeningBaseDomain D d .old := interior_subset hzS
    change planeLift Δ (fun q => (φ q:ℂ)) (moebiusPlane (A i)⁻¹ (z.re,z.im)) = (F (z.re,z.im):ℂ)
    rw [hM,actual_planeLift_projection,hEval z z hOld.1.1 rfl,
      actual_opening_chamber_cutoff_on_retained_old Δ φ hOld.1.2 hOld.2]
  have hWedge : EqOn F (fun p => wedgeInterpolation d (logOpeningTrace (oldQuotientRailTrace Δ φ)) p.1 p.2)
      (Prod.swap ⁻¹' openingRetainedWedge d) := by
    intro p hp
    have hy : 0 < p.2 := hp.1.1.1
    let z : ℍ := ⟨⟨p.1,p.2⟩,hy⟩
    have hW : z ∈ nativeOpeningWedge d := hp
    have hW' := actual_native_opening_wedge_subset_base_piece D hd hDR hW
    have hWclosed := openingRetainedWedge_subset_closed d hp
    have hdy := (mul_le_mul_of_nonneg_left hWclosed.1.2 hd.le).trans hDR
    change F (z.re,z.im) = _
    rw [hEval z z hW'.1.1 rfl,
      actual_opening_chamber_cutoff_on_closed_wedge Δ φ hd hDR hTrace hW'.1.2 hWclosed]
    exact original_opening_wedge_cutoff_eq_interpolation hd _ hTrace hy hdy
  have hExterior : EqOn F 1 E := by
    rintro _ ⟨z,hz,rfl⟩
    have hzCov : z ∈ ⋃ γ : l.group, (fun z : ℍ => γ • z) '' openingPhysicalChamber D d := by
      rw [actual_opening_physical_chambers_cover t R hd]
      exact mem_univ _
    obtain ⟨γ,w,hw,rfl⟩ := mem_iUnion.mp hzCov
    have hNot : w ∉ openingTargetHalfDisk d := by
      intro hF
      have hOn : w ∈ openingPhysicalChamber D d ∩ K₀ := by
        rw [actual_opened_core_eq_target_half_disk_in_physical_chamber t R hd]
        exact ⟨hw,hF⟩
      exact hz (hInv γ w hOn.2)
    rw [hEval _ w hw (OrbitSurface.projection_smul l.group γ w)]
    exact ite_eq_right hNot
  obtain ⟨hCoverQ,hCoverZ⟩ := actual_opening_core_ae_retained_pieces t R hd hDR
  have hCoverK : ∀ᵐ q ∂OrbitSurface.area l.group, q ∈ K →
      q ∈ π '' nativeOpeningWedge d ∨ q ∈ ⋃ i, π '' ((fun z : ℍ => A i • z) '' S i) := by
    filter_upwards [hCoverQ] with q hq hqK
    rcases hq hqK with h|h
    · exact Or.inl h
    · exact Or.inr (mem_iUnion.mpr ⟨(),(hA ()).symm ▸ h⟩)
  have hCoverE : ∀ᵐ z : ℍ ∂volume, (z.re,z.im) ∈ E ∨
      π z ∈ π '' nativeOpeningWedge d ∨ π z ∈ ⋃ i, π '' ((fun z : ℍ => A i • z) '' S i) := by
    filter_upwards [hCoverZ] with z hz
    by_cases h : z ∈ K₀
    · rcases hz h with hw|hs
      · exact Or.inr (Or.inl hw)
      · exact Or.inr (Or.inr (mem_iUnion.mpr ⟨(),(hA ()).symm ▸ hs⟩))
    · exact Or.inl ⟨z,h,rfl⟩
  let F₀ := originalRealLift Δ φ
  let gx (p : Plane) := ((lineDeriv ℝ F₀ p (1,0):ℝ):ℂ)
  let gy (p : Plane) := ((lineDeriv ℝ F₀ p (0,1):ℝ):ℂ)
  have hOld : IsWeakGradient Δ (fun q => (φ q:ℂ)) gx gy := old_opening_plane_lift_weak_gradient Δ hφ
  obtain ⟨ψ,Gx,Gy,hCont,hLip,hR,hW,hL2,hWeak,hEnergy,_,hPasted⟩ := hAssemble Unit J
    L hL Y hY (hSmall.trans (min_le_left _ _)) Δ l.group φ M hφ (fun y hy _ => hOldTrace y hy) gx gy hOld
    tile f hCov hAgree hMove hLocal hValues K B hKF U hU hBU hPlateau
    S (fun _ => isOpen_interior.measurableSet) A (fun _ => hQ.1)
    (fun i => (hA i).symm ▸ hQ.2) hPair O hOpenO hUpO (fun _ z hz => mem_image_of_mem _ hz)
    E hOpenE hUpE hSame hWedge hExterior (native_opening_wedge_projection_injOn D hd hDR) hCoverK hCoverE
  have hArea := actual_opening_retained_support_area_le t R hd hDR hY hYrib
    φ ψ hφ.continuous hAll (fun z hz => by
      have hOld : z ∈ actualOpeningBaseDomain D d .old := interior_subset hz
      calc
        _ = F (openingPlaneCoords z) := hPasted z
        _ = _ := (hEval z z hOld.1.1 rfl).trans
          (actual_opening_chamber_cutoff_on_retained_old Δ φ hOld.1.2 hOld.2))
  exact ⟨ψ,Gx,Gy,hCont,hLip,hR,hW,hL2,hWeak,hArea,
    (weakEnergy_eq_gradientEnergy l.group hWeak).symm.trans_le hEnergy⟩

/-- The original deterministic O.2 cutoff follows on every actual
degree-one opening with the prescribed smallness. The actual core restriction has square-integrable function and
weak derivatives, as well as both original costs and the whole-waist plateau. -/
theorem original_actual_finite_degree_one_opening_h1_cutoff :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ (t : StrictFiniteTree 0) (R : FiniteRealization t.val)
      {L Y : ℝ} (hL : 0 < L), 1 < Y → L*Y ≤ ε →
      let Δ := R.cusps.lift.group
      letI := R.cusps.discrete
      letI := R.cusps.free
      ∀ (φ : OrbitSurface Δ → ℝ) (M : NNReal), LipschitzWith M φ →
        (∀ q, φ q ∈ Icc (0:ℝ) 1) →
        (∀ y ≥ Y, ∀ (hy : 0 < y) (x : ℝ),
          φ (OrbitSurface.projection Δ (openingRailPoint x y hy)) = 1) →
        let Γ := openingFoldSurfaceGroup R.geometry.atlas (openingStrength L) (openingStrength_pos hL).le
        let l := openingFoldCoherentLift R.geometry.atlas (openingStrength L) (openingStrength_pos hL).le
        letI := native_free_of_torsionFree _ Γ.property.2
        letI := lift_discrete (Deck Γ) l
        letI := lift_free (Deck Γ) l
        HasLiftedOpeningH1Cutoff Γ l
          (OrbitSurface.area Δ (Function.support φ)+ENNReal.ofReal (C*L))
          (weakEnergy Δ (fun q => (φ q:ℂ))+ENNReal.ofReal (C*(M:ℝ)^2*L^2*Y)) := by
  obtain ⟨ε,C,hε,hC,hCutoff⟩ := original_actual_finite_degree_one_opening_h1_cutoff_nonincreasing_area
  refine ⟨ε,C,hε,hC,?_⟩
  intro t R L Y hL hY hSmall
  dsimp only
  intro φ M hφ hRange hHigh
  obtain ⟨ψ,gx,gy,hCont,hLip,hR,hW,hL2,hWeak,hArea,hEnergy⟩ :=
    hCutoff t R hL hY hSmall φ M hφ hRange hHigh
  exact ⟨ψ,gx,gy,hCont,hLip,hR,hW,hL2,hWeak,
    hArea.trans (by simp),hEnergy⟩

/-- The original deterministic O.2 cutoff follows on every actual
degree-one opening with the prescribed smallness. Both original
constant-order costs and the whole-waist plateau hold. -/
theorem original_actual_finite_degree_one_opening_cutoff :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ (t : StrictFiniteTree 0) (R : FiniteRealization t.val)
      {L Y : ℝ} (hL : 0 < L), 1 < Y → L*Y ≤ ε →
      let Δ := R.cusps.lift.group
      letI := R.cusps.discrete
      letI := R.cusps.free
      ∀ (φ : OrbitSurface Δ → ℝ) (M : NNReal), LipschitzWith M φ →
        (∀ q, φ q ∈ Icc (0:ℝ) 1) →
        (∀ y ≥ Y, ∀ (hy : 0 < y) (x : ℝ),
          φ (OrbitSurface.projection Δ (openingRailPoint x y hy)) = 1) →
        HasActualCoreOpeningCutoff
          (openingFoldSurfaceGroup R.geometry.atlas (openingStrength L) (openingStrength_pos hL).le)
          (OrbitSurface.area Δ (Function.support φ)+ENNReal.ofReal (C*L))
          (weakEnergy Δ (fun q => (φ q:ℂ))+ENNReal.ofReal (C*(M:ℝ)^2*L^2*Y)) := by
  obtain ⟨ε,C,hε,hC,hCutoff⟩ := original_actual_finite_degree_one_opening_h1_cutoff
  refine ⟨ε,C,hε,hC,?_⟩
  intro t R L Y hL hY hSmall
  let Δ := R.cusps.lift.group
  let : DiscreteTopology Δ := R.cusps.discrete
  let : IsCancelSMul Δ ℍ := R.cusps.free
  dsimp only
  intro φ M hφ hRange hHigh
  let Γ := openingFoldSurfaceGroup R.geometry.atlas (openingStrength L) (openingStrength_pos hL).le
  let l := openingFoldCoherentLift R.geometry.atlas (openingStrength L) (openingStrength_pos hL).le
  let : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree _ Γ.property.2
  let : DiscreteTopology l.group := lift_discrete (Deck Γ) l
  let : IsCancelSMul l.group ℍ := lift_free (Deck Γ) l
  obtain ⟨ψ,gx,gy,hCont,hLip,hR,hW,_,hWeak,hArea,hEnergy⟩ :=
    hCutoff t R hL hY hSmall φ M hφ hRange hHigh
  exact has_actual_core_opening_cutoff_of_lift Γ l _ _
    ⟨ψ,hCont,hLip,hR,hW,hArea,(weakEnergy_eq_gradientEnergy l.group hWeak).trans_le hEnergy⟩

end WP.V5.Brownian.BC.OpeningHead
