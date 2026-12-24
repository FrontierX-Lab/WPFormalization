import Papers.WP.Proof.Geometry.ActualStarHarmonicTrial.ActualGlobalStarTrial
import Papers.WP.Proof.Geometry.ActualFiniteCutCuspSeparation

/-! Borel measurability of the constructed quotient trial follows from its
actual continuous collar restrictions and the genuine cut-component baseline.
No measurability of a chosen geometric witness is postulated. -/

noncomputable section
open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.FermiCollar
open ClassicalTargets WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut GlobalFactory
open WP.Geometry.HyperbolicCollar

variable (Gamma : Subgroup SL(2, ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma))

theorem actualCoreBaseline_measurable (a : Components Gamma F → ℂ) :
    Measurable (actualCoreBaseline Gamma F a) := by
  classical
  have hm := (actualCoreBaseline_continuousOn Gamma F a).measurable_piecewise
    (g := fun _ => (0 : ℂ)) continuousOn_const
      (cutTrace_compact Gamma F).isClosed.measurableSet.compl
  have he : (complement Gamma F).piecewise (actualCoreBaseline Gamma F a) (fun _ => 0) =
      actualCoreBaseline Gamma F a := by
    funext x
    by_cases hx : x ∈ complement Gamma F
    · simp only [Set.piecewise, ite_eq_left hx]
    · simp only [Set.piecewise, ite_eq_right hx, actualCoreBaseline, dite_eq_right hx]
  exact he ▸ hm

variable (hs : ∀ c ∈ F,
      InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))

theorem actualGlobalStarTrial_measurable (R : F → ℝ) (hR : ∀ c, 0 < R c)
    (a : Components Gamma F → ℂ) : Measurable (actualGlobalStarTrial Gamma F hs hd R a) := by
  classical
  let u := actualGlobalStarTrial Gamma F hs hd R a
  let V : Set (OrbitSurface Gamma) := ⋃ c : F, classCollar Gamma c.val
  have hV : IsOpen V := isOpen_iUnion fun _ => isOpen_lt (continuous_infDist_pt _) continuous_const
  apply measurable_of_isOpen
  intro U hU
  have he : u ⁻¹' U = (⋃ c : F, classCollar Gamma c.val ∩ u ⁻¹' U) ∪
      (Vᶜ ∩ actualCoreBaseline Gamma F a ⁻¹' U) := by
    ext x
    constructor
    · intro hx
      by_cases hc : ∃ c : F, x ∈ classCollar Gamma c.val
      · obtain ⟨c, hc⟩ := hc
        exact Or.inl (mem_iUnion.mpr ⟨c, hc, hx⟩)
      · refine Or.inr ⟨?_, ?_⟩
        · simpa only [V, mem_compl_iff, mem_iUnion, not_exists] using hc
        · change actualCoreBaseline Gamma F a x ∈ U
          rw [← actualGlobalStarTrial_outside_collars Gamma F hs hd R a x
            (by simpa only [not_exists] using hc)]
          exact hx
    · rintro (hx | hx)
      · obtain ⟨c, hc⟩ := mem_iUnion.mp hx
        exact hc.2
      · change u x ∈ U
        rw [show u x = actualCoreBaseline Gamma F a x from
          actualGlobalStarTrial_outside_collars Gamma F hs hd R a x
            (fun c hc => hx.1 (mem_iUnion.mpr ⟨c, hc⟩))]
        exact hx.2
  rw [he]
  exact (MeasurableSet.iUnion fun c =>
    ((actualGlobalStarTrial_continuousOn_collar Gamma F hs hd R a c (hR c)).isOpen_inter_preimage
      (isOpen_lt (continuous_infDist_pt _) continuous_const) hU).measurableSet).union
        (hV.measurableSet.compl.inter ((actualCoreBaseline_measurable Gamma F a) hU.measurableSet))

end WP.V5.Stage1.FermiCollar
