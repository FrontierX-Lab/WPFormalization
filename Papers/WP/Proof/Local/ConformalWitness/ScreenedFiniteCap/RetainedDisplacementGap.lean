import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.FrontierWaistPowers
import Papers.WP.Proof.Geometry.ShortPrimitiveAxis

/-! Combining the interior waist estimate, the single actual frontier
waist, and the literal cusp cutoff gives a deck displacement gap. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.CoreCover WP.V5.Local.WindowGroup WP.V5.Local.BallBorel
open WP.V5.Local.ConformalWitness.AnchoredHull WP.Geometry.HyperbolicThin WP.V5.Local.WordGraphBorel
open WP.V5.Stage1 WP.V5.Task2.CriticalMoving.Joint
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicModel.Axial.Classification WP.Geometry.HyperbolicMargulis

/-- A physical primitive waist of length below one half is simple. The
ordinary embedded short-axis result is used on the same coherent quotient. -/
private theorem simple_native_short_primitive
    (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) (b : PSL2)
    (hb : IsPrimitiveIn Γ.val.group b) (hAx : IsAxial b) (hL : pslWaistLength b < 1/2) :
    hasSimpleWaistTrace Γ b := by
  let := CoherentLift.lift_discrete (Deck Γ) l
  let := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
  let := CoherentLift.lift_free (Deck Γ) l
  let z := l.equivalence.symm (⟨b,hb.1⟩ : Deck Γ)
  have hz : (l.equivalence z : PSL2) = b := by simp only [z,MulEquiv.apply_symm_apply]
  have hHyp : 2 < |Matrix.trace (z : SL(2,ℝ)).val| := by
    have hz' := (l.projects z).trans hz
    exact (isAxial_mk_iff _).mp (hz' ▸ hAx)
  have hp : IsPrimitiveIn Γ.val.group (l.equivalence z : PSL2) := hz ▸ hb
  let u := primitiveAxis l.group z hHyp ((CoherentLift.primitiveIn_iff (Deck Γ) l z).mp hp).2
  have hMove (s : ℝ) : b • u.axis s = u.axis (s+u.period) := by
    rw [← hz,CoherentLift.lift_action]
    exact hyperbolicAxis_translates _ _ _
  have hPeriod : pslWaistLength b = u.period :=
    pslWaistLength_eq_period b u.axis u.isometry u.period u.period_pos hMove
  apply (hasSimpleWaistTrace_iff_proj_injective Γ b hb.1 u.axis u.isometry
    u.period u.period_pos hMove).mpr
  intro s hs t ht he
  apply raw_short_axis_injOn l.group u (hPeriod ▸ hL) hs ht
  apply (liftHomeomorph Γ l).injective
  exact he

/-- The whole true deck group has a displacement gap away from its deep
cusp sets, once its convex-core frontier is the one actual simple waist.
The constants retain the explicit generating-window and cusp cutoffs. -/
theorem retained_displacement_gap_of_generating_window
    (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) (N : ℕ)
    (hGen : generatedGroup (actualFullWindow Γ N) = Γ.val.group)
    (hNC : ¬ IsCyclic (Deck Γ)) (b : PSL2)
    (hb : IsPrimitiveIn Γ.val.group b) (hAxB : IsAxial b) (hSB : hasSimpleWaistTrace Γ b)
    (hFront : frontier (coreDomain Γ.val.group) ⊆ translatedAxis Γ b)
    (t r : ℝ) (hShort : 2*r ≤ 1/2)
    (hBoundary : 2*r ≤ pslWaistLength b)
    (hCusp : 2*r ≤ 2*Real.arsinh (Real.exp (-t)/2))
    (hI : Real.exp (2*(N : ℝ))*Real.sinh r ≤ Real.sinh (1/4))
    (z : ℍ) (hz : ¬groupDeepCusp Γ z t) :
    ∀ g ∈ Γ.val.group, g ≠ 1 → 2*r ≤ dist z (g • z) := by
  intro g hg hg1
  by_contra! hMove
  by_cases hAx : IsAxial g
  · obtain ⟨D⟩ := exists_wordRootData Γ g hg hAx
    let a := (D.root.deck : PSL2)
    have ha : IsAxial a :=
      ⟨D.root.axis,D.root.isometry,D.root.period,D.root.period_pos,D.root.translates⟩
    have hp : IsPrimitiveIn Γ.val.group a := by
      refine ⟨D.root.deck.property,axial_ne_one ha,?_⟩
      intro c hc m hm hEq
      exact D.root.primitive ⟨c,hc⟩ m hm (Subtype.ext hEq)
    have hPeriod : pslWaistLength a = D.root.period :=
      pslWaistLength_eq_period a D.root.axis D.root.isometry D.root.period
        D.root.period_pos D.root.translates
    have hLt : pslWaistLength a < 2*r := by
      rw [hPeriod]
      exact (D.period_le_word_displacement z).trans_lt hMove
    have hSimple := simple_native_short_primitive Γ l a hp ha (hLt.trans_le hShort)
    by_cases hInt : (axisSet a ∩ interior (coreDomain Γ.val.group)).Nonempty
    · have hG := interior_waist_length_gap_of_generating_window Γ l N hGen hNC a hp ha hSimple hInt
      have hLt' : Real.sinh (pslWaistLength a/2) < Real.sinh r :=
        Real.sinh_strictMono (by linarith only [hLt])
      exact (not_lt_of_ge hG) ((mul_lt_mul_of_pos_left hLt' (Real.exp_pos _)).trans_le hI)
    · have hSub : axisSet a ⊆ translatedAxis Γ b := by
        intro y hy
        apply hFront
        refine ⟨subset_closure (hull_contains _ ?_),fun h => hInt ⟨y,hy,h⟩⟩
        exact mem_iUnion.mpr ⟨D.root.deck, mem_iUnion.mpr ⟨ha,hy⟩⟩
      have hL := axial_on_waist_lifts_length_ge Γ a b hp.1 ha hb hAxB hSB hSub
      exact hLt.not_ge (hBoundary.trans hL)
  · exact hz ⟨g,hg,hg1,hAx,hMove.trans_le hCusp⟩

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
