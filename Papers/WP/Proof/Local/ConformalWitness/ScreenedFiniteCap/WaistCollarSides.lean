import Papers.WP.Proof.Geometry.ActualCutTrimmedMass.ActualTrimmedPrimitiveCollars
import Papers.WP.Proof.Geometry.ActualNativeCuffFlux.AxisWaist
import Papers.WP.Proof.Geometry.ActualFiniteCutCuspSeparation

/-! The two actual sides of an embedded simple waist's ordinary collar.
These are connected regions of the same complete quotient surface. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set Metric Filter
open scoped UpperHalfPlane MatrixGroups _root_.Topology

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.Geometry.HyperbolicModel Axial Axial.Classification Axial.CyclicCoordinates
open WP.Geometry.HyperbolicCollar PrimitiveAxisBridge FreeLoops WP.External.HyperbolicPacking
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.CuffFlux

variable (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

/-- A genuine simple waist has an open collar whose complement of the waist
is covered by two connected subsets of the original quotient. -/
theorem actual_simple_waist_collar_sides_with_slices (c : Classes.Primitive Δ)
    (hSimple : InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c))) :
    ∃ (V : Set (OrbitSurface Δ)) (A : Bool→Set (OrbitSurface Δ)),
      IsOpen V ∧ Classes.trace Δ c ⊆ V ∧
      (∀ b,IsPreconnected (A b)) ∧ (∀ b,A b⊆(Classes.trace Δ c)ᶜ) ∧
      (V ∩ (Classes.trace Δ c)ᶜ ⊆ ⋃ b, A b) ∧
      ∀ b, ∀ y ∈ Classes.trace Δ c, ∀ V₀ ∈ 𝓝 y,
        ∃ V' ∈ 𝓝 y, V' ⊆ V ∩ V₀ ∧ IsPreconnected (A b ∩ V') ∧ (A b ∩ V').Nonempty := by
  let u := Classes.representative Δ c
  let γ := (deckEquiv Δ).symm u.deck
  have hdeck : u.deck=deckEquiv Δ γ := ((deckEquiv Δ).apply_symm_apply u.deck).symm
  have hγ := representedAxis_hyperbolic Δ u γ hdeck
  have hL := translationLength_pos γ hγ
  let w := Real.arsinh (1/Real.sinh (translationLength γ/2))
  have hw : 0<w := by
    dsimp only [w]
    rw [←Real.arsinh_zero]
    exact Real.arsinh_strictMono (one_div_pos.mpr (Real.sinh_pos_iff.mpr (by positivity)))
  have hh := Real.sinh_pos_iff.mpr hw
  let T := Classes.trace Δ c
  have ht : T=OrbitSurface.projection Δ '' range (hyperbolicAxis γ hγ) :=
    representedAxis_projected_trace_eq Δ u γ hγ hdeck
  let V := {p | infDist p T<w}
  let p : ℝ×ℝ→OrbitSurface Δ := OrbitSurface.projection Δ ∘ (coordinates γ hγ).symm
  let I (b : Bool) := if b then Ioo 0 (Real.sinh w) else Ioo (-Real.sinh w) 0
  let A (b : Bool) := p '' (I b ×ˢ Ico 0 (translationLength γ))
  have hConv (b : Bool) : Convex ℝ (I b ×ˢ Ico 0 (translationLength γ)) := by
    cases b <;> exact (convex_Ioo _ _).prod (convex_Ico _ _)
  have hInj := simple_lift_projection_injOn_standard_strip Δ (primitiveLoop Δ u)
    (primitiveLoop_simple_of_period_inj Δ u hSimple) (primitiveLift Δ u) (fun _=>rfl)
    γ (primitiveLift_endpoints Δ u) hγ
  have hOpen : IsOpen V := isOpen_lt (continuous_infDist_pt T) continuous_const
  have hT : T⊆V := fun _ hp=>by change infDist _ T<w; rw [infDist_zero_of_mem hp]; exact hw
  have hStrip (q : ℝ×ℝ) (hq : q.1∈Ioo (-Real.sinh w) (Real.sinh w))
      (hQ : q.2∈Ico 0 (translationLength γ)) :
      (coordinates γ hγ).symm q∈tubePeriodStrip γ hγ w := ⟨q,⟨hq,hQ⟩,rfl⟩
  have hZero (q : ℝ×ℝ) (hq : q.1=0) :
      (coordinates γ hγ).symm q=hyperbolicAxis γ hγ q.2 := by
    apply (coordinates γ hγ).injective
    rw [(coordinates γ hγ).apply_symm_apply,coordinates_actual_hyperbolicAxis]
    exact Prod.ext hq rfl
  have hAxisPeriod (t : ℝ) : ∃ s∈Ico 0 (translationLength γ),
      OrbitSurface.projection Δ (hyperbolicAxis γ hγ s)=OrbitSurface.projection Δ (hyperbolicAxis γ hγ t) := by
    have hP : Function.Periodic (OrbitSurface.projection Δ ∘ hyperbolicAxis γ hγ) (translationLength γ) := by
      intro x
      change OrbitSurface.projection Δ (hyperbolicAxis γ hγ (x+translationLength γ))=
        OrbitSurface.projection Δ (hyperbolicAxis γ hγ x)
      rw [←hyperbolicAxis_translates γ hγ]
      exact OrbitSurface.projection_smul Δ γ (hyperbolicAxis γ hγ x)
    exact ⟨toIcoMod hL 0 t,toIcoMod_mem_Ico' hL t,hP.sub_zsmul_eq (toIcoDiv hL 0 t)⟩
  have hAP (b : Bool) : A b ⊆ Tᶜ := by
    intro q hq
    obtain ⟨r,hr,rfl⟩ := hq
    have hr' : r.1∈Ioo (-Real.sinh w) (Real.sinh w) ∧ r.1≠0 := by
      have hi : r.1 ∈ I b := hr.1
      cases b
      · change r.1∈Ioo (-Real.sinh w) 0 at hi
        exact ⟨⟨hi.1,hi.2.trans hh⟩,ne_of_lt hi.2⟩
      · change r.1∈Ioo 0 (Real.sinh w) at hi
        exact ⟨⟨(neg_lt_zero.mpr hh).trans hi.1,hi.2⟩,ne_of_gt hi.1⟩
    intro hP
    change p r∈T at hP
    rw [ht] at hP
    obtain ⟨_,⟨t,rfl⟩,he⟩ := hP
    obtain ⟨s,hs,hps⟩ := hAxisPeriod t
    have h0 : hyperbolicAxis γ hγ s∈tubePeriodStrip γ hγ w := by
      refine ⟨(0,s),⟨⟨neg_lt_zero.mpr hh,hh⟩,hs⟩,?_⟩
      exact hZero (0,s) rfl
    have hEq := hInj (hStrip r hr'.1 hr.2) h0 (he.symm.trans hps.symm)
    exact hr'.2 (by
      have hC := congrArg (coordinates γ hγ) hEq
      rw [(coordinates γ hγ).apply_symm_apply,coordinates_actual_hyperbolicAxis] at hC
      exact congrArg Prod.fst hC)
  have hCover : V ∩ Tᶜ ⊆ ⋃ b, A b := by
    rintro q ⟨hq,hn⟩
    have hMem : q∈OrbitSurface.projection Δ '' tubePeriodStrip γ hγ w := by
      rw [projection_image_axisPeriodStrip Δ γ hγ,←ht]
      exact hq
    obtain ⟨z,⟨r,hr,rfl⟩,rfl⟩ := hMem
    have hne : r.1≠0 := by
      intro he
      apply hn
      change p r∈T
      rw [ht]
      exact ⟨hyperbolicAxis γ hγ r.2,mem_range_self _,congrArg (OrbitSurface.projection Δ) (hZero r he).symm⟩
    rcases lt_or_gt_of_ne hne with hNeg|hPos
    · exact mem_iUnion.mpr ⟨false, r, ⟨⟨hr.1.1,hNeg⟩,hr.2⟩,rfl⟩
    · exact mem_iUnion.mpr ⟨true, r, ⟨⟨hPos,hr.1.2⟩,hr.2⟩,rfl⟩
  have hCont : Continuous p :=
    (OrbitSurface.continuous_projection Δ).comp (coordinates γ hγ).symm.continuous
  have hMapOpen : IsOpenMap p :=
    (OrbitSurface.isOpenQuotientMap_projection Δ).isOpenMap.comp (coordinates γ hγ).symm.isOpenMap
  have hAll (b : Bool) : A b = p '' (I b ×ˢ (univ : Set ℝ)) := by
    apply Subset.antisymm (image_mono (prod_mono_right (subset_univ _)))
    rintro _ ⟨r, hr, rfl⟩
    have hPer : Function.Periodic (fun t => p (r.1, t)) (translationLength γ) := by
      intro t
      have he : (coordinates γ hγ).symm (r.1, t + translationLength γ) =
          (γ : SL(2, ℝ)) • (coordinates γ hγ).symm (r.1, t) := by
        apply (coordinates γ hγ).injective
        rw [(coordinates γ hγ).apply_symm_apply, coordinates_smul,
          (coordinates γ hγ).apply_symm_apply]
      change OrbitSurface.projection Δ ((coordinates γ hγ).symm (r.1, t + translationLength γ)) =
        OrbitSurface.projection Δ ((coordinates γ hγ).symm (r.1, t))
      rw [he]
      exact OrbitSurface.projection_smul Δ γ _
    exact ⟨(r.1, toIcoMod hL 0 r.2), ⟨hr.1, toIcoMod_mem_Ico' hL r.2⟩,
      hPer.sub_zsmul_eq (toIcoDiv hL 0 r.2)⟩
  have hDis : Disjoint (A false) (A true) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨r, hr, rfl⟩ ⟨s, hs, he⟩
    have hrI : r.1 ∈ Ioo (-Real.sinh w) 0 := hr.1
    have hsI : s.1 ∈ Ioo 0 (Real.sinh w) := hs.1
    have hre := hInj (hStrip s ⟨(neg_lt_zero.mpr hh).trans hsI.1, hsI.2⟩ hs.2)
      (hStrip r ⟨hrI.1, hrI.2.trans hh⟩ hr.2) he
    have hsR : s.1 = r.1 := by
      have h := congrArg (coordinates γ hγ) hre
      rw [(coordinates γ hγ).apply_symm_apply, (coordinates γ hγ).apply_symm_apply] at h
      exact congrArg Prod.fst h
    exact (lt_asymm hsI.1) (hsR.symm ▸ hrI.2)
  refine ⟨V, A, hOpen, hT, fun b => (hConv b).isPreconnected.image p hCont.continuousOn,
    hAP, hCover, ?_⟩
  intro b q hq V₀ hV₀
  have hqV : q ∈ V := hT hq
  change q ∈ T at hq
  rw [ht] at hq
  obtain ⟨_, ⟨t, rfl⟩, rfl⟩ := hq
  have he : p (0, t) = OrbitSurface.projection Δ (hyperbolicAxis γ hγ t) :=
    congrArg (OrbitSurface.projection Δ) (hZero (0, t) rfl)
  rw [← he] at hV₀ hqV ⊢
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp
    (hCont.continuousAt.preimage_mem_nhds (inter_mem (hOpen.mem_nhds hqV) hV₀))
  let d := min r (Real.sinh w)
  have hd : 0 < d := lt_min hr hh
  let B := Metric.ball (0 : ℝ) d ×ˢ Metric.ball t d
  let V' := p '' B
  have hBOpen : IsOpen B := isOpen_ball.prod isOpen_ball
  have hVB : V' ⊆ V ∩ V₀ := by
    rintro _ ⟨z, hz, rfl⟩
    apply hBall
    rw [← ball_prod_same]
    exact ⟨Metric.ball_subset_ball (min_le_left _ _) hz.1,
      Metric.ball_subset_ball (min_le_left _ _) hz.2⟩
  have hV' : V' ∈ 𝓝 (p (0, t)) :=
    (hMapOpen B hBOpen).mem_nhds ⟨(0, t), ⟨mem_ball_self hd, mem_ball_self hd⟩, rfl⟩
  have hBand (z : ℝ × ℝ) (hz : z ∈ B) : z.1 ∈ Ioo (-Real.sinh w) (Real.sinh w) := by
    have hDist : |z.1| < d := by simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hz.1
    exact abs_lt.mp (hDist.trans_le (min_le_right _ _))
  have hEq : A b ∩ V' = p '' ((I b ×ˢ (univ : Set ℝ)) ∩ B) := by
    apply Subset.antisymm
    · rintro a ⟨ha, z, hz, rfl⟩
      have hWide := hBand z hz
      suffices hZ : z.1 ∈ I b by
        exact ⟨z, ⟨⟨hZ, mem_univ _⟩, hz⟩, rfl⟩
      rcases lt_trichotomy z.1 0 with hn | h0 | hp
      · have hAn : p z ∈ A false := by
          rw [hAll]
          exact ⟨z, ⟨⟨hWide.1, hn⟩, mem_univ _⟩, rfl⟩
        cases b
        · exact ⟨hWide.1, hn⟩
        · exact (Set.disjoint_left.mp hDis hAn ha).elim
      · have hTrace : p z ∈ T := by
          rw [ht]
          exact ⟨hyperbolicAxis γ hγ z.2, mem_range_self _, congrArg (OrbitSurface.projection Δ) (hZero z h0).symm⟩
        exact (hAP b ha hTrace).elim
      · have hAp : p z ∈ A true := by
          rw [hAll]
          exact ⟨z, ⟨⟨hp, hWide.2⟩, mem_univ _⟩, rfl⟩
        cases b
        · exact (Set.disjoint_left.mp hDis ha hAp).elim
        · exact ⟨hp, hWide.2⟩
    · rintro _ ⟨z, ⟨hz, hzB⟩, rfl⟩
      refine ⟨?_, ⟨z, hzB, rfl⟩⟩
      rw [hAll]
      exact ⟨z, hz, rfl⟩
  have hI (b : Bool) : Convex ℝ (I b) := by cases b <;> exact convex_Ioo _ _
  have hB : Convex ℝ B := (convex_ball _ _).prod (convex_ball _ _)
  refine ⟨V', hV', hVB, ?_, ?_⟩
  · rw [hEq]
    exact (((hI b).prod convex_univ).inter hB).isPreconnected.image p hCont.continuousOn
  · rw [hEq]
    let v := if b then d / 2 else -(d / 2)
    have hv : |v| < d := by cases b <;> simp [v, abs_of_pos (half_pos hd), half_lt_self hd]
    have hZ : (v, t) ∈ B :=
      ⟨by simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hv, mem_ball_self hd⟩
    have hWide := hBand (v, t) hZ
    have hvSign : v ∈ I b := by
      cases b
      · exact ⟨hWide.1, by change -(d / 2) < 0; linarith⟩
      · exact ⟨by change 0 < d / 2; positivity, hWide.2⟩
    exact ⟨p (v, t), ⟨(v, t), ⟨⟨hvSign, mem_univ _⟩, hZ⟩, rfl⟩⟩

/-- The global collar partition used in the fixed-surface finite-side count. -/
theorem actual_simple_waist_open_collar_sides (c : Classes.Primitive Δ)
    (hSimple : InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c))) :
    ∃ (V : Set (OrbitSurface Δ)) (A : Bool → Set (OrbitSurface Δ)),
      IsOpen V ∧ Classes.trace Δ c ⊆ V ∧
      (∀ b, IsPreconnected (A b)) ∧ (∀ b, A b ⊆ (Classes.trace Δ c)ᶜ) ∧
      V ∩ (Classes.trace Δ c)ᶜ ⊆ ⋃ b, A b := by
  obtain ⟨V, A, hV, hT, hA, hAP, hCover, _⟩ :=
    actual_simple_waist_collar_sides_with_slices Δ c hSimple
  exact ⟨V, A, hV, hT, hA, hAP, hCover⟩

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
