import Papers.WP.Proof.RandomGeometry.V5CuspOpening.MarkedOpeningTrialCore

/-! Borel tests for open balls meeting the actual core frontier. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency.types false

open Set MeasureTheory Metric Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.CuspOpening

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.BorderedWP
open WP.V5.Local.CoreCover
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel.ConvexDomain

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}

private def openingCore (ρ : OpeningRepresentation R) : Set ℍ :=
  coreDomain ρ.val.hom.range

private theorem opening_core_closure_interior (ρ : OpeningRepresentation R) :
    closure (interior (openingCore ρ)) = openingCore ρ := by
  let C := openingCore ρ
  let T := klein '' C
  have hInt : (interior T).Nonempty := by
    obtain ⟨z,hz⟩ := ρ.property
    exact ⟨klein z, (Set.ext_iff.mp (preimage_interior_klein_image C) z).mpr hz⟩
  have hCl := (convex_klein_image C (coreDomain_convex _)).closure_interior_eq_closure_of_nonempty_interior hInt
  have hOpen := klein_chart_openEmbedding.isOpenMap
  rw [← preimage_interior_klein_image C, ← hOpen.preimage_closure_eq_closure_preimage continuous_klein,
    hCl,hOpen.preimage_closure_eq_closure_preimage continuous_klein,
    Set.preimage_image_eq _ klein_injective]
  exact (show IsClosed C from coreDomain_closed _).closure_eq

private theorem preconnected_klein_ball (c : ℂ) (r : ℝ) :
    IsPreconnected (klein ⁻¹' ball c r) := by
  have hr : ball c r ∩ ball (0:ℂ) 1 ⊆ range klein := by
    rw [← image_univ,klein_image_univ]
    exact inter_subset_right
  have h := ((convex_ball c r).inter (convex_ball (0:ℂ) 1)).isPreconnected.preimage_of_isOpenMap
    klein_injective klein_chart_openEmbedding.isOpenMap hr
  rwa [preimage_inter,inter_eq_left.mpr (fun z _ => by
    simpa only [mem_preimage,mem_ball,dist_zero_right] using klein_norm_lt_one z)] at h

private theorem klein_ball_hits_opening_frontier_iff
    (ρ : OpeningRepresentation R) (c : ℂ) (r : ℝ) :
    ((klein ⁻¹' ball c r) ∩ frontier (openingCore ρ)).Nonempty ↔
      ((klein ⁻¹' ball c r) ∩ openingCore ρ).Nonempty ∧
      ((klein ⁻¹' ball c r) ∩ (openingCore ρ)ᶜ).Nonempty := by
  let C := openingCore ρ
  let B := klein ⁻¹' ball c r
  have hB : IsOpen B := isOpen_ball.preimage continuous_klein
  have hC : IsClosed C := coreDomain_closed _
  change (B ∩ frontier C).Nonempty ↔ (B ∩ C).Nonempty ∧ (B ∩ Cᶜ).Nonempty
  constructor
  · rintro ⟨z,hz,hF⟩
    refine ⟨⟨z,hz,hC.frontier_subset hF⟩,?_⟩
    have hCl : z ∈ closure Cᶜ := by
      exact frontier_subset_closure ((frontier_compl C).symm ▸ hF)
    exact (mem_closure_iff_nhds.mp hCl) B (hB.mem_nhds hz)
  · rintro ⟨⟨z,hz,hzC⟩,hOut⟩
    by_contra hNo
    have hSub : B ⊆ interior C ∪ Cᶜ := by
      intro y hy
      by_cases hyC : y ∈ C
      · refine Or.inl ?_
        by_contra hyI
        exact hNo ⟨y,hy,by rw [hC.frontier_eq]; exact ⟨hyC,hyI⟩⟩
      · exact Or.inr hyC
    have hIn : (B ∩ interior C).Nonempty := by
      have hzCl : z ∈ closure (interior C) := (opening_core_closure_interior ρ).symm ▸ hzC
      exact (mem_closure_iff_nhds.mp hzCl) B (hB.mem_nhds hz)
    obtain ⟨y,_,hyI,hyOut⟩ :=
      (preconnected_klein_ball c r) (interior C) Cᶜ isOpen_interior hC.isOpen_compl hSub hIn hOut
    exact hyOut (interior_subset hyI)

/-- A fixed Klein ball hits the literal frontier precisely when countable
dense samples find both sides. The finite positive core is full dimensional
by the actual mixed marked representation condition. -/
theorem measurableSet_klein_ball_hits_opening_frontier (c : ℂ) (r : ℝ) :
    MeasurableSet {ρ : OpeningRepresentation R |
      ((klein ⁻¹' ball c r) ∩ frontier (openingCore ρ)).Nonempty} := by
  let B := klein ⁻¹' ball c r
  have hB : IsOpen B := isOpen_ball.preimage continuous_klein
  obtain ⟨D,hD,hDense⟩ := TopologicalSpace.exists_countable_dense ℍ
  let : Countable D := hD.to_subtype
  let X := OpeningRepresentation R
  rw [show {ρ : X | (B ∩ frontier (openingCore ρ)).Nonempty} =
      (⋃ d : D, {ρ : X | d.val ∈ B ∧ d.val ∈ openingCore ρ}) ∩
      (⋃ d : D, {ρ : X | d.val ∈ B ∧ d.val ∉ openingCore ρ}) by
    ext ρ
    simp only [mem_ofPred_eq,mem_iUnion,mem_inter_iff]
    rw [klein_ball_hits_opening_frontier_iff ρ c r]
    refine and_congr ⟨?_,?_⟩ ⟨?_,?_⟩
    · rintro ⟨z,hz,hzC⟩
      have hzInt : z ∈ closure (interior (openingCore ρ)) := (opening_core_closure_interior ρ).symm ▸ hzC
      have hIn := (mem_closure_iff_nhds.mp hzInt) B (hB.mem_nhds hz)
      obtain ⟨d,⟨hd,hdC⟩,hdD⟩ :=
        hDense.inter_open_nonempty _ (hB.inter isOpen_interior) hIn
      exact ⟨⟨d,hdD⟩,hd,interior_subset hdC⟩
    · rintro ⟨d,hd,hdC⟩
      exact ⟨d.val,hd,hdC⟩
    · intro hOut
      obtain ⟨d,⟨hd,hdC⟩,hdD⟩ :=
        hDense.inter_open_nonempty _ (hB.inter (coreDomain_closed _).isOpen_compl) hOut
      exact ⟨⟨d,hdD⟩,hd,hdC⟩
    · rintro ⟨d,hd,hdC⟩
      exact ⟨d.val,hd,hdC⟩]
  have hCoreAt (d : ℍ) : MeasurableSet {ρ : X | d ∈ openingCore ρ} := by
    have hPair : Measurable (fun ρ : X => (ρ,d)) := measurable_id.prodMk measurable_const
    change MeasurableSet ((fun ρ : X => (ρ,d)) ⁻¹'
      {p : OpeningRepresentation R × ℍ | p.2 ∈ coreDomain p.1.val.hom.range})
    exact (measurableSet_opening_core (R:=R)).preimage hPair
  apply MeasurableSet.inter
  · exact MeasurableSet.iUnion fun d => (MeasurableSet.const (d.val ∈ B)).inter (hCoreAt d.val)
  · exact MeasurableSet.iUnion fun d => (MeasurableSet.const (d.val ∈ B)).inter (hCoreAt d.val).compl

private def kleinWindowRadius (k : ℕ) : ℝ := 1 - 1 / ((k:ℝ)+1)

theorem measurableSet_opening_full_plateau :
    letI : MeasurableSpace C(ℍ,ℝ) := borel _
    MeasurableSet {p : OpeningRepresentation R × C(ℍ,ℝ) |
      frontier (openingCore p.1) ⊆ interior {z : ℍ | p.2 z = 1}} := by
  let : MeasurableSpace C(ℍ,ℝ) := borel _
  let : BorelSpace C(ℍ,ℝ) := ⟨rfl⟩
  let X := OpeningRepresentation R × C(ℍ,ℝ)
  obtain ⟨D,hD,hDense⟩ := TopologicalSpace.exists_countable_dense ℂ
  let : Countable D := hD.to_subtype
  let ballTest (c : ℂ) (r : ℝ) : Set (OpeningRepresentation R) :=
    {ρ | ((klein ⁻¹' ball c r) ∩ frontier (openingCore ρ)).Nonempty}
  let constantTest (c : ℂ) (r : ℝ) : Set C(ℍ,ℝ) :=
    {f | EqOn f 1 (klein ⁻¹' ball c r)}
  have hConst (c : ℂ) (r : ℝ) : IsClosed (constantTest c r) := by
    rw [show constantTest c r = ⋂ z : (klein ⁻¹' ball c r), {f : C(ℍ,ℝ) | f z.val = 1} by
      ext f
      simp only [constantTest,mem_ofPred_eq,EqOn,mem_iInter,Subtype.forall]
      rfl]
    exact isClosed_iInter fun z => isClosed_eq (continuous_eval_const z.val) continuous_const
  let active (k m : ℕ) (c : D) (r : ℚ) : Prop :=
    ‖c.val‖ ≤ kleinWindowRadius k ∧ 0 < (r:ℝ) ∧ (r:ℝ) < 1 / ((m:ℝ)+1)
  have hForm (p : X) :
      frontier (openingCore p.1) ⊆ interior {z : ℍ | p.2 z = 1} ↔
      ∀ k : ℕ, ∃ m : ℕ, ∀ c : D, ∀ r : ℚ, active k m c r →
        p.1 ∈ ballTest c.val r → p.2 ∈ constantTest c.val r := by
    let F := frontier (openingCore p.1)
    constructor
    · intro hF k
      let t := (kleinWindowRadius k + 1) / 2
      have hRv : kleinWindowRadius k < 1 := sub_lt_self _ (by positivity)
      have ht : kleinWindowRadius k < t := by dsimp [t]; linarith
      have ht' : t < 1 := by dsimp [t]; linarith
      let Q := closure (klein '' F)
      let K := closedBall (0:ℂ) t ∩ Q
      let U := klein '' interior {z : ℍ | p.2 z = 1}
      have hK : IsCompact K := (isCompact_closedBall _ _).inter_right isClosed_closure
      have hU : IsOpen U := klein_chart_openEmbedding.isOpenMap _ isOpen_interior
      have hCl : klein ⁻¹' Q = F := by
        dsimp [Q]
        rw [klein_chart_openEmbedding.isOpenMap.preimage_closure_eq_closure_preimage continuous_klein,
          Set.preimage_image_eq _ klein_injective,isClosed_frontier.closure_eq]
      have hKU : K ⊆ U := by
        intro z hz
        have hzNorm : ‖z‖ < 1 := (by
          simpa only [mem_closedBall,dist_zero_right] using hz.1 : ‖z‖ ≤ t).trans_lt ht'
        have hzBall : z ∈ ball (0:ℂ) 1 := by rwa [mem_ball,dist_zero_right]
        obtain ⟨v,_,hv⟩ := (show z ∈ klein '' (univ : Set ℍ) from klein_image_univ ▸ hzBall)
        have hvF : v ∈ F := by
          rw [←hCl]
          change klein v ∈ Q
          exact hv.symm ▸ hz.2
        exact ⟨v,hF hvF,hv⟩
      obtain ⟨η,hη,hTH⟩ := hK.exists_thickening_subset_open hU hKU
      obtain ⟨m,hm⟩ := exists_nat_one_div_lt (lt_min (sub_pos.mpr ht) (half_pos hη))
      refine ⟨m,?_⟩
      intro c r hActive hHit w hw
      obtain ⟨z,hz,hzF⟩ := hHit
      have hzDist : dist (klein z) c.val < (r:ℝ) := hz
      have hwDist : dist (klein w) c.val < (r:ℝ) := hw
      have hrSmall : (r:ℝ) < min (t - kleinWindowRadius k) (η/2) := hActive.2.2.trans hm
      have hzNorm : ‖klein z‖ ≤ t := by
        have hTri := dist_triangle (klein z) c.val (0:ℂ)
        rw [dist_zero_right,dist_zero_right] at hTri
        linarith [min_le_left (t-kleinWindowRadius k) (η/2),hActive.1]
      have hzK : klein z ∈ K :=
        ⟨by rwa [mem_closedBall,dist_zero_right],subset_closure ⟨z,hzF,rfl⟩⟩
      have hClose : dist (klein w) (klein z) < η := by
        have hTri := dist_triangle (klein w) c.val (klein z)
        rw [dist_comm c.val (klein z)] at hTri
        linarith [min_le_right (t-kleinWindowRadius k) (η/2)]
      obtain ⟨v,hv,he⟩ := hTH (Metric.mem_thickening_iff.mpr ⟨klein z,hzK,hClose⟩)
      change p.2 w = 1
      have hvOne : v ∈ {z : ℍ | p.2 z = 1} := interior_subset hv
      exact (klein_injective he) ▸ hvOne
    · intro h z hz
      have hzNorm := klein_norm_lt_one z
      obtain ⟨k,hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hzNorm)
      have hzK : ‖klein z‖ < kleinWindowRadius k := by
        dsimp [kleinWindowRadius]
        linarith
      obtain ⟨m,hm⟩ := h k
      obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (lt_min (by positivity : 0 < 1 / ((m:ℝ)+1)) (sub_pos.mpr hzK))
      obtain ⟨c,hc,hcD⟩ := hDense.inter_open_nonempty (ball (klein z) r) isOpen_ball
        ⟨klein z,mem_ball_self hr⟩
      have hcDist : dist c (klein z) < (r:ℝ) := hc
      have hcNorm : ‖c‖ ≤ kleinWindowRadius k := by
        have hTri := dist_triangle c (klein z) (0:ℂ)
        rw [dist_zero_right,dist_zero_right] at hTri
        linarith [min_le_right (1 / ((m:ℝ)+1)) (kleinWindowRadius k - ‖klein z‖)]
      have hzBall : z ∈ klein ⁻¹' ball c r := by
        change dist (klein z) c < (r:ℝ)
        simpa only [dist_comm] using hcDist
      have hOne := hm ⟨c,hcD⟩ r ⟨hcNorm,hr,hr'.trans_le (min_le_left _ _)⟩ ⟨z,hzBall,hz⟩
      exact interior_maximal (fun x hx => hOne hx) (isOpen_ball.preimage continuous_klein) hzBall
  have hBorel (k m : ℕ) (c : D) (r : ℚ) :
      MeasurableSet {p : X | active k m c r → p.1 ∈ ballTest c.val r → p.2 ∈ constantTest c.val r} := by
    have hActive : MeasurableSet {p : X | active k m c r} := MeasurableSet.const _
    have hHit : MeasurableSet {p : X | p.1 ∈ ballTest c.val r} :=
      (measurableSet_klein_ball_hits_opening_frontier _ _).preimage measurable_fst
    have hOne : MeasurableSet {p : X | p.2 ∈ constantTest c.val r} :=
      (hConst _ _).measurableSet.preimage measurable_snd
    convert hActive.compl.union (hHit.compl.union hOne) using 1
    ext p
    simp only [mem_ofPred_eq,mem_union,mem_compl_iff]
    tauto
  rw [show {p : X | frontier (openingCore p.1) ⊆ interior {z : ℍ | p.2 z = 1}} =
      ⋂ k : ℕ, ⋃ m : ℕ, ⋂ c : D, ⋂ r : ℚ,
        {p : X | active k m c r → p.1 ∈ ballTest c.val r → p.2 ∈ constantTest c.val r} by
    ext p
    simp only [mem_ofPred_eq,mem_iInter,mem_iUnion]
    exact hForm p]
  exact MeasurableSet.iInter fun k => MeasurableSet.iUnion fun m =>
    MeasurableSet.iInter fun c => MeasurableSet.iInter fun r => hBorel k m c r

theorem measurableSet_klein_ball_hits_marked_frontier (c : ℂ) (r : ℝ) :
    MeasurableSet {ρ : MarkedRepresentation P L |
      ((klein ⁻¹' ball c r) ∩ frontier (coreDomain ρ.val.hom.range)).Nonempty} := by
  change MeasurableSet (openingRepresentationOfMarked ⁻¹'
    {ρ : OpeningRepresentation R | ((klein ⁻¹' ball c r) ∩ frontier (openingCore ρ)).Nonempty})
  exact (measurableSet_klein_ball_hits_opening_frontier c r).preimage
    continuous_opening_representation_of_marked.measurable

theorem measurableSet_marked_opening_full_plateau :
    letI : MeasurableSpace C(ℍ,ℝ) := borel _
    MeasurableSet {p : MarkedRepresentation P L × C(ℍ,ℝ) |
      frontier (coreDomain p.1.val.hom.range) ⊆ interior {z : ℍ | p.2 z = 1}} := by
  change MeasurableSet ((fun p : MarkedRepresentation P L × C(ℍ,ℝ) =>
    (openingRepresentationOfMarked p.1,p.2)) ⁻¹'
      {p : OpeningRepresentation R × C(ℍ,ℝ) |
        frontier (openingCore p.1) ⊆ interior {z : ℍ | p.2 z = 1}})
  exact measurableSet_opening_full_plateau.preimage
    ((continuous_opening_representation_of_marked.measurable.comp measurable_fst).prodMk measurable_snd)

end WP.V5.CuspOpening
