import Papers.WP.Proof.Geometry.MarkedParabolicPants.ShortIntervalMarkedTransport
import Papers.WP.Proof.Geometry.MarkedParabolicPants.SmoothRelativeMarkedAverage
import Papers.WP.Proof.Geometry.MarkedParabolicPants.MarkedPairCoreInterior
import Papers.WP.Proof.Geometry.MarkedParabolicPants.UniformMovingPairProperness

/-! The genuine compact relative marked parabolic pants transport, on
the original parameter, markings, cusp band and convex hull. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

open Set Filter Function Topology Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.MarkedPantsFamilyProposal

open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Local WP.V5.Local.CoreCover

private theorem compact_marked_parameter {I : Set ℝ} (hI : IsOpen I) {s₀ : ℝ}
    (hs₀ : s₀ ∈ I) {X Y : ℝ → SL(2,ℝ)}
    (hX : SmoothMatrixEntries I X) (hY : SmoothMatrixEntries I Y)
    (hTr : ∀ s ∈ I, Matrix.trace (X s * Y s).val < -2) :
    ∃ (a : ℝ) (V : Set ℝ), 2 < a ∧ IsCompact V ∧ s₀ ∈ interior V ∧ V ⊆ I ∧
      ∀ s ∈ V, a ≤ markedPairWidth (X s) (Y s) := by
  let w (s : ℝ) := markedPairWidth (X s) (Y s)
  let a := (2+w s₀)/2
  have hw : 2 < w s₀ := markedPairWidth_gt_two (hTr _ hs₀)
  have ha : 2 < a := by dsimp only [a]; linarith
  have haw : a < w s₀ := by dsimp only [a]; linarith
  let U := I ∩ w ⁻¹' Ioi a
  have hU : IsOpen U := (markedPairWidth_smooth hX hY hTr).continuousOn.isOpen_inter_preimage hI isOpen_Ioi
  have hsU : s₀ ∈ U := ⟨hs₀,haw⟩
  obtain ⟨r,hr,hrU⟩ := Metric.isOpen_iff.mp hU s₀ hsU
  let V := closedBall s₀ (r/2)
  have hV₀ : s₀ ∈ interior V := mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ (half_pos hr))
  have hVU : V ⊆ U := (closedBall_subset_ball (half_lt_self hr)).trans hrU
  exact ⟨a,V,ha,isCompact_closedBall _ _,hV₀,fun s hs => (hVU hs).1,fun s hs => (hVU hs).2.le⟩

private theorem original_core_compact_image_near
    {I : Set ℝ} (hI : IsOpen I) {s₀ : ℝ} (hI₀ : s₀ ∈ I)
    {X Y : ℝ → SL(2,ℝ)} (hX : SmoothMatrixEntries I X) (hY : SmoothMatrixEntries I Y)
    {φ : ℝ → ℍ → ℍ} {U : Set ℍ} (hU : IsOpen U)
    (hφ : ContinuousOn (fun p : ℝ × ℍ => φ p.1 p.2) (I ×ˢ U))
    (hBase : ∀ z ∈ U, φ s₀ z=z)
    {K : Set ℍ} (hK : IsCompact K) (hKU : K ⊆ U)
    (hKCore : K ⊆ interior (coreDomain (pairEffectiveGroup (X s₀) (Y s₀)))) :
    ∃ J : Set ℝ, IsOpen J ∧ s₀ ∈ J ∧
      ∀ s ∈ J, φ s '' K ⊆ interior (coreDomain (pairEffectiveGroup (X s) (Y s))) := by
  let T : Set (ℝ × ℍ) := {p | φ p.1 p.2 ∈ interior (coreDomain (pairEffectiveGroup (X p.1) (Y p.1)))}
  have hT : ({s₀} : Set ℝ) ×ˢ K ⊆ interior T := by
    rintro ⟨s,z⟩ ⟨hs,hz⟩
    change s = s₀ at hs
    subst s
    apply mem_interior_iff_mem_nhds.mpr
    have h := marked_pair_core_interior_eventually hI hI₀ hX hY (hKCore hz)
    let F (p : ℝ × ℍ) := (p.1,φ p.1 p.2)
    have hC : ContinuousAt F (s₀,z) := continuous_fst.continuousAt.prodMk
      (hφ.continuousAt ((hI.prod hU).mem_nhds ⟨hI₀,hKU hz⟩))
    have hF : F (s₀,z) = (s₀,z) := Prod.ext rfl (hBase z (hKU hz))
    have hh : Tendsto F (𝓝 (s₀,z)) (𝓝 (s₀,z)) := by
      simpa only [hF] using hC.tendsto
    exact hh.eventually h
  obtain ⟨J,O,hJ,_,hJ₀,hO,hJO⟩ :=
    generalized_tube_lemma isCompact_singleton hK isOpen_interior hT
  refine ⟨J,hJ,hJ₀ (mem_singleton s₀),?_⟩
  intro s hs y hy
  obtain ⟨x,hx,rfl⟩ := hy
  have hIn : ((s,x) : ℝ × ℍ) ∈ J ×ˢ O := ⟨hs,hO hx⟩
  show (s,x) ∈ T
  exact interior_subset (hJO hIn)

theorem actual_compact_marked_transport : CompactMarkedParabolicPantsTransport := by
  intro I hI X Y P Q hX hY hP _hQ hXF hYF hTr hFaith hDis hFree s₀ hs₀ K K₀ hK hK₀ hKCore a b ha hb
  let B := framedCompactBand (P s₀) a b
  let H := displacementRegion (X s₀) (1/4)
  let W₀ := K ∪ K₀
  let ρ := pairRepresentation (X s₀) (Y s₀)
  let moving (s : ℝ) := pairRepresentation (X s) (Y s)
  let C (s : ℝ) := P s * (P s₀)⁻¹
  let motion (s : ℝ) (z : ℍ) := C s • z
  let : DiscreteTopology ρ.range := hDis s₀ hs₀
  let : IsCancelSMul ρ.range ℍ := hFree s₀ hs₀
  obtain ⟨c,V,hc,hV,hV₀,hVI,hVwidth⟩ := compact_marked_parameter hI hs₀ hX hY hTr
  have hMover (L : Set ℍ) (hL : IsCompact L) :
      ({g : FreeGroup Bool | ∃ s ∈ V,∃ z ∈ L,moving s g • z ∈ L} : Set (FreeGroup Bool)).Finite :=
    moving_pair_finite_compact_movers hV hc (fun i j => (hX i j).mono hVI)
      (fun i j => (hY i j).mono hVI) (fun i j => (hP i j).mono hVI)
      (fun s hs => hXF s (hVI hs)) (fun s hs => hYF s (hVI hs))
      (fun s hs => hTr s (hVI hs)) hVwidth L hL
  have hFixed (L : Set ℍ) (hL : IsCompact L) :
      ({g : FreeGroup Bool | ∃ z ∈ L,ρ g • z ∈ L} : Set (FreeGroup Bool)).Finite :=
    (hMover L hL).subset (fun _ hg => ⟨s₀,interior_subset hV₀,hg⟩)
  have hBH : B ⊆ H := framedCompactBand_subset_first_horoball (hXF s₀ hs₀) ha
  obtain ⟨W⟩ := exists_relative_marked_weights ρ hFixed W₀ B H (hK.union hK₀)
    (framedCompactBand_isCompact _ _ _) (isOpen_displacementRegion _ _) hBH
  let hF := markedWeight_locallyFinite W hFixed
  let U₀ := markedAverageDomain W
  let φ := markedAveragePoint W moving motion hF
  have hφBase (z : ℍ) (hz : z ∈ U₀) : φ s₀ z = z := by
    exact markedAveragePoint_base W moving motion hF s₀ rfl
      (fun w => by dsimp [motion,C]; rw [mul_inv_cancel,one_smul]) hz
  have hφCusp (s : ℝ) (hs : s ∈ I) (z : ℍ) (hz : z ∈ B) : φ s z = motion s z := by
    apply markedAveragePoint_relative W moving motion hF s hz _ hBH
    exact fun g p hp hg => first_cusp_motion_intertwines_overlap
      (X s₀) (Y s₀) (P s₀) (X s) (Y s) (P s)
      (hXF s₀ hs₀) (hXF s hs) (hFaith s₀ hs₀) g p hp hg
  have hφEquiv (s : ℝ) (_hs : s ∈ I) (g : FreeGroup Bool) (z : ℍ) (hz : z ∈ U₀) :
      φ s (ρ g • z) = moving s g • φ s z :=
    markedAveragePoint_equivariant W moving motion hF s g hz
  have hC : SmoothMatrixEntries I C := SmoothMatrixEntries.mul (B := fun _ => (P s₀)⁻¹) hP (fun _ _ => contDiffOn_const)
  have hφSmooth := markedAveragePoint_smooth W hF (pairRepresentation_smooth_entries hX hY) hC
  have hContain : W₀ ∪ B ⊆ U₀ := markedAverageDomain_covers W
  obtain ⟨T⟩ := exists_shortInterval_marked_transport hI hs₀ ρ
    (pairRepresentation_smooth_entries hX hY) ((hK.union hK₀).union (framedCompactBand_isCompact _ _ _))
    (markedAverageDomain_open W) hContain hφSmooth
    (fun g z hz => markedAverageDomain_invariant W g hz) hφEquiv hφBase hV hV₀ hVI hMover
  let J₀ := Ioo (s₀-T.radius) (s₀+T.radius)
  have hsJ₀ : s₀ ∈ J₀ := ⟨sub_lt_self _ T.radius_pos,lt_add_of_pos_right _ T.radius_pos⟩
  have hφCont : ContinuousOn (fun p : ℝ × ℍ => φ p.1 p.2) (J₀ ×ˢ T.source) := by
    apply UpperHalfPlane.isEmbedding_coe.isInducing.continuousOn_iff.mpr
    let e (p : ℝ × ℍ) : ℝ × ℂ := (p.1,p.2)
    have he : Continuous e := continuous_fst.prodMk (UpperHalfPlane.continuous_coe.comp continuous_snd)
    refine (T.smooth.continuousOn.comp he.continuousOn ?_).congr ?_
    · intro p hp
      exact ⟨hp.1,mem_image_of_mem _ hp.2⟩
    · intro p _
      exact (planeExpression_coe _ _).symm
  have hK₀T : K₀ ⊆ T.source := fun z hz => T.source_contains (Or.inl (Or.inr hz))
  obtain ⟨L,hL,hsL,hCore⟩ := original_core_compact_image_near
    (I := J₀) isOpen_Ioo hsJ₀ (fun i j => (hX i j).mono T.interval_inside)
    (fun i j => (hY i j).mono T.interval_inside) T.source_open hφCont T.base hK₀ hK₀T hKCore
  obtain ⟨r,hr,hrBall⟩ := Metric.isOpen_iff.mp (isOpen_Ioo.inter hL) s₀ ⟨hsJ₀,hsL⟩
  let J := Ioo (s₀-r) (s₀+r)
  have hJ : J ⊆ J₀ ∩ L := by simpa only [J,Real.ball_eq_Ioo] using hrBall
  have hJ' : J ⊆ J₀ := fun _ hs => (hJ hs).1
  have hImgEq : {p : ℝ × ℂ | p.1 ∈ J ∧ ∃ z ∈ T.source,(φ p.1 z : ℂ) = p.2} =
      Prod.fst ⁻¹' J ∩ {p : ℝ × ℂ | p.1 ∈ J₀ ∧ ∃ z ∈ T.source,(φ p.1 z : ℂ) = p.2} := by
    ext p
    exact ⟨fun hp => ⟨hp.1,hJ' hp.1,hp.2⟩,fun hp => ⟨hp.1,hp.2.2⟩⟩
  refine ⟨r,T.source,φ,T.inverse,hr,hJ'.trans T.interval_inside,T.source_open,T.source_contains,
    T.invariant,T.base,T.smooth.mono (prod_mono_left hJ'),?_,?_,?_⟩
  · rw [hImgEq]
    exact (isOpen_Ioo.preimage continuous_fst).inter T.image_open
  · rw [hImgEq]
    exact T.inverse_smooth.mono inter_subset_right
  · intro s hs
    obtain ⟨hOpen,hLeft,hRight,hEq'⟩ := T.same_fibre s (hJ' hs)
    refine ⟨hOpen,hLeft,hRight,hEq',hCore s (hJ hs).2,?_⟩
    intro x hx y hy
    have hB : P s₀ • horizontalCoordinates.symm (x,y) ∈ B := ⟨(x,y),⟨hx,hy⟩,rfl⟩
    rw [hφCusp s (T.interval_inside (hJ' hs)) _ hB]
    change (P s * (P s₀)⁻¹) • (P s₀ • horizontalCoordinates.symm (x,y)) = _
    simp only [mul_smul,inv_smul_smul]

#print axioms actual_compact_marked_transport

end WP.V5.Stage1.MarkedPantsFamilyProposal
