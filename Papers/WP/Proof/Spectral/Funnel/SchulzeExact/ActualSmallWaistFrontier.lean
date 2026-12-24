import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.LiteralPositiveCoreTopology
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.RetainedDisplacementGap
import Papers.WP.Proof.Geometry.ActualPantsGeneratingPair.FigureEight

/-! The literal short third generator is a whole physical core wall. The
original two parabolics give one bounded generating window near the endpoint. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier WP.V5.Local.Joint
open WP.V5.Local.WindowGroup WP.V5.Local.CoreCover WP.V5.Local.BallBorel WP.V5.Local.WindowSupport
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.V5.Stage1 WP.V5.Stage1.PantsGeneratingPair
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Task2.CriticalMoving.Joint
open WP.V5.Spectral.FunnelPingPongProof WP.V5.Spectral.FunnelWaistBorel
open WP.V5.Stage1.FunnelSmoothFamily WP.V5.Spectral.FunnelEnergyProof
open WP.Geometry.HyperbolicModel Axial Classification
open WP.Geometry.HyperbolicThin PrimitiveAxisBridge

private theorem literal_generator_window :
    ∃ N : ℕ, ∀ s : Waist, s.val ≤ 1 →
      generatedGroup (actualFullWindow (sourceParabolicAtWaist s.val s.property) N) =
        (sourceParabolicAtWaist s.val s.property).val.group := by
  let d (b : Bool) (s : ℝ) := dist UpperHalfPlane.I
    (wordMatrix s (FreeGroup.of b) • UpperHalfPlane.I)
  have hCont (b : Bool) : Continuous (d b) :=
    continuous_const.dist ((wordMatrix_continuous (FreeGroup.of b)).smul continuous_const)
  have hBound (b : Bool) : BddAbove (d b '' Icc (0 : ℝ) 1) :=
    (isCompact_Icc.image (hCont b)).bddAbove
  obtain ⟨L,hL⟩ := hBound false
  obtain ⟨R,hR⟩ := hBound true
  obtain ⟨N,hN⟩ := exists_nat_ge (max L R)
  refine ⟨N,fun s hs => le_antisymm (generated_full_window_le _ _) ?_⟩
  let w := 2 * Real.cosh (s.val / 4)
  let F := sourcePSLHom w
  change F.range ≤ generatedGroup (actualFullWindow (sourceParabolicAtWaist s.val s.property) N)
  rw [← Subgroup.map_top, ← FreeGroup.closure_range_of, MonoidHom.map_closure]
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨_,⟨b,rfl⟩,rfl⟩
  apply Subgroup.subset_closure
  apply (mem_actualFullWindow _ _ _).mpr
  refine ⟨⟨FreeGroup.of b,rfl⟩,?_⟩
  change d b s.val ≤ (N : ℝ)
  have hmem (b : Bool) : d b s.val ∈ d b '' Icc (0 : ℝ) 1 :=
    mem_image_of_mem _ ⟨s.property.le,hs⟩
  cases b
  · exact (hL (hmem false)).trans ((le_max_left L R).trans hN)
  · exact (hR (hmem true)).trans ((le_max_right L R).trans hN)

/-- The original AB axis lies wholly in the actual frontier, uniformly for
sufficiently small positive waists. The axis is the marked third element. -/
theorem exists_literal_small_waist_actual_frontier :
    ∃ δ > (0 : ℝ), ∀ s : Waist, s.val < δ →
      axisSet (QuotientGroup.mk (generatingWord (2 * Real.cosh (s.val / 4)) 1) : PSL2) ⊆
        frontier (coreDomain (sourceParabolicAtWaist s.val s.property).val.group) := by
  obtain ⟨N,hN⟩ := literal_generator_window
  let q := Real.sinh (1 / 4) / Real.exp (2 * (N : ℝ))
  let δ := min (1 / 2) (2 * Real.arsinh q)
  have hq : 0 < q := div_pos (Real.sinh_pos_iff.mpr (by norm_num)) (Real.exp_pos _)
  have hδ : 0 < δ := lt_min (by norm_num) (mul_pos (by norm_num) (Real.arsinh_pos_iff.mpr hq))
  refine ⟨δ,hδ,?_⟩
  intro s hs
  let w := 2 * Real.cosh (s.val / 4)
  let hw := source_waist_parameter_gt_two s.val s.property
  let Λ := sourceParabolicAtWaist s.val s.property
  let l := literalWaistLift s
  let a : PSL2 := QuotientGroup.mk (generatingWord w 1)
  have hPrim : IsPrimitiveIn Λ.val.group a := actual_generating_word_primitive w hw 1
  let : IsCancelSMul (Deck Λ) ℍ := parabolicSurfaceGroup_free w hw
  let : DiscreteTopology l.group := CoherentLift.lift_discrete (Deck Λ) l
  let : IsCancelSMul l.group ℍ := CoherentLift.lift_free (Deck Λ) l
  let γ := l.equivalence.symm (⟨a,hPrim.1⟩ : Deck Λ)
  have hProj : (l.equivalence γ : PSL2) = a := by simp [γ]
  have hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val| := by
    have he := (l.projects γ).trans hProj
    rw [← isAxial_mk_iff,he]
    exact (isAxial_mk_iff _).mpr (generating_word_hyperbolic w hw 1 le_rfl)
  have hPrimitive : ∀ g : l.group, ∀ m : ℕ, 2 ≤ m → g ^ m ≠ γ := by
    have h : IsPrimitiveIn Λ.val.group (l.equivalence γ : PSL2) := by
      rw [hProj]
      exact hPrim
    exact ((CoherentLift.primitiveIn_iff (Deck Λ) l γ).mp h).2
  let u := primitiveAxis l.group γ hγ hPrimitive
  have hTrans (t : ℝ) : a • u.axis t = u.axis (t + u.period) := by
    rw [← hProj,CoherentLift.lift_action]
    exact hyperbolicAxis_translates _ _ _
  have hA := generating_word_hyperbolic w hw 1 le_rfl
  have hReal : u.period = s.val := by
    rw [← pslWaistLength_eq_period a u.axis u.isometry u.period u.period_pos hTrans]
    exact (pslWaistLength_eq_period a (hyperbolicAxis (generatingWord w 1) hA)
      (isometry_hyperbolicAxis _ hA)
      (translationLength (generatingWord w 1)) (translationLength_pos _ hA) (by
        intro t
        exact hyperbolicAxis_translates _ hA t)).trans (actual_waist_length s.val s.property)
  have hSmall : s.val < 1 / 2 := hs.trans_le (min_le_left _ _)
  have hSimple : hasSimpleWaistTrace Λ a := by
    apply (hasSimpleWaistTrace_iff_proj_injective Λ a hPrim.1 u.axis u.isometry
      u.period u.period_pos hTrans).mpr
    intro x hx y hy he
    exact raw_short_axis_injOn l.group u (hReal.symm ▸ hSmall) hx hy
      ((liftHomeomorph Λ l).injective he)
  have hAx : IsAxial a := ⟨u.axis,u.isometry,u.period,u.period_pos,hTrans⟩
  have hLen :=
    (pslWaistLength_eq_period a u.axis u.isometry u.period u.period_pos hTrans).trans hReal
  have hGen := hN s (hSmall.le.trans (by norm_num))
  have hNo : ¬(axisSet a ∩ interior (coreDomain Λ.val.group)).Nonempty := by
    intro hInside
    have hGap := interior_waist_length_gap_of_generating_window Λ l N hGen
      (sourceParabolicAtWaist_noncyclic s.val s.property) a hPrim hAx hSimple hInside
    have hThin : s.val / 2 < Real.arsinh q := by
      have := hs.trans_le (min_le_right (1 / 2) (2 * Real.arsinh q))
      linarith
    have hBound := mul_lt_mul_of_pos_left (Real.sinh_strictMono hThin)
      (Real.exp_pos (2 * (N : ℝ)))
    rw [Real.sinh_arsinh] at hBound
    rw [hLen] at hGap
    have hEq : Real.exp (2 * (N : ℝ)) * q = Real.sinh (1 / 4) := by
      dsimp only [q]
      rw [mul_div_cancel₀ _ (Real.exp_pos _).ne']
    rw [hEq] at hBound
    exact hBound.not_ge hGap
  intro z hz
  exact ⟨subset_closure (axisSet_subset_core Λ.val.group a hPrim.1 hAx hz),
    fun hi => hNo ⟨z,hz,hi⟩⟩

end WP.V5.Spectral.SchulzeExact
