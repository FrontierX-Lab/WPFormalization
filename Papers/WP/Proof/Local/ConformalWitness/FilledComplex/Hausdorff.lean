import Papers.WP.Proof.Local.ConformalWitness.FilledComplex.ClosedRadialTail

noncomputable section
open Set Complex Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.FilledComplex
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Local.ConformalWitness.CuspDiskFamily
variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

def classRadialTail (c : ParabolicCuspClass Γ) (a : ℝ) : Set (OrbitSurface Γ) :=
  classDiskMap Γ fillCut fillCut_pos c '' {w : PuncturedDisk fillRadius | ‖w.val‖ ≤ a}

theorem isClosed_classRadialTail (c : ParabolicCuspClass Γ) (a : ℝ) (ha : a < fillRadius) :
    IsClosed (classRadialTail Γ c a) := by
  change IsClosed (radialTail Γ (cuspClassPrimitive Γ c).val (cuspClassFrame Γ c)
    (cuspClassShift Γ c) (cuspClassFrame_form Γ c) (cuspClassShift_ne_zero Γ c)
    fillCut fillCut_pos a)
  exact isClosed_radialTail Γ (cuspClassPrimitive Γ c).val (cuspClassPrimitive Γ c).property
    (cuspClassFrame Γ c) (cuspClassShift Γ c) (cuspClassFrame_form Γ c)
    (cuspClassShift_ne_zero Γ c) fillCut fillCut_pos (by norm_num) a ha

theorem exists_radialTail_avoiding (p : OrbitSurface Γ) (c : ParabolicCuspClass Γ) :
    ∃ a : ℝ, 0 < a ∧ a < fillRadius ∧ p ∉ classRadialTail Γ c a := by
  by_cases hp : p ∈ Set.range (classDiskMap Γ fillCut fillCut_pos c)
  · obtain ⟨w, rfl⟩ := hp
    have hw : 0 < ‖w.val‖ := norm_pos_iff.mpr w.property.1
    refine ⟨‖w.val‖ / 2, by positivity, ?_, ?_⟩
    · exact (half_lt_self hw).trans w.property.2
    · rintro ⟨v, hv, he⟩
      have hvw := (classDiskMap_isOpenEmbedding Γ fillCut fillCut_pos fillCut_small c).injective he
      subst v
      change ‖w.val‖ ≤ ‖w.val‖ / 2 at hv
      linarith
  · have hr : 0 < fillRadius := cuspDiskRadius_pos fillCut
    refine ⟨fillRadius / 2, by positivity, half_lt_self hr, ?_⟩
    rintro ⟨w, _, hw⟩
    exact hp ⟨w, hw⟩

/-- True disjoint open neighborhoods in the actual filling, built from a
smaller actual closed radial tail and its ORIGINAL-Q complement. -/
theorem separate_old_center (p : OrbitSurface Γ) (c : ParabolicCuspClass Γ) :
    ∃ U V : Set (FilledPoint Γ), IsOpen U ∧ IsOpen V ∧
      oldPoint Γ p ∈ U ∧ newPoint Γ c ∈ V ∧ Disjoint U V := by
  obtain ⟨a, ha, har, hp⟩ := exists_radialTail_avoiding Γ p c
  let U := oldPoint Γ '' (classRadialTail Γ c a)ᶜ
  let W : Set FillDisk := {v | ‖v.val‖ < a}
  let V := centerChart Γ c '' W
  have hU : IsOpen U := (oldPoint_isOpenMap Γ) _ (isClosed_classRadialTail Γ c a har).isOpen_compl
  have hV : IsOpen V := (centerChart_isOpenMap Γ c) _
    (isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const)
  refine ⟨U, V, hU, hV, ⟨p, hp, rfl⟩, ?_, ?_⟩
  · let z : FillDisk := ⟨0, by simpa only [norm_zero] using cuspDiskRadius_pos fillCut⟩
    refine ⟨z, ?_, by simp [centerChart, z]⟩
    change ‖(0 : ℂ)‖ < a
    simpa only [norm_zero] using ha
  · apply Set.disjoint_left.mpr
    rintro _ ⟨q, hq, rfl⟩ ⟨v, hv, he⟩
    by_cases hv0 : v.val = 0
    · simp [centerChart, hv0, newPoint, oldPoint] at he
    · have hqp : classDiskMap Γ fillCut fillCut_pos c ⟨v.val, hv0, v.property⟩ = q := by
        apply (show Function.Injective (oldPoint Γ) from Sum.inl_injective)
        simpa [centerChart, hv0] using he
      apply hq
      refine ⟨⟨v.val, hv0, v.property⟩, ?_, hqp⟩
      change ‖v.val‖ ≤ a
      exact (show ‖v.val‖ < a from hv).le

/-- Hausdorffness follows from the actual geometric tail separation. The
coinduced topology is NOT declared Hausdorff by a chosen instance. -/
instance filledT2 : T2Space (FilledPoint Γ) where
  t2 := by
    intro x y hxy
    cases x with
    | inl p =>
      cases y with
      | inl q =>
        have hpq : p ≠ q := by intro h; cases h; exact hxy rfl
        obtain ⟨U, V, hU, hV, hp, hq, hd⟩ := t2_separation hpq
        refine ⟨oldPoint Γ '' U, oldPoint Γ '' V,
          (oldPoint_isOpenMap Γ) U hU, (oldPoint_isOpenMap Γ) V hV,
          ⟨p, hp, rfl⟩, ⟨q, hq, rfl⟩, ?_⟩
        apply Set.disjoint_left.mpr
        rintro _ ⟨p', hp', rfl⟩ ⟨q', hq', he⟩
        have heq : q' = p' := (show Function.Injective (oldPoint Γ) from Sum.inl_injective) he
        subst q'
        exact Set.disjoint_left.mp hd hp' hq'
      | inr c => exact separate_old_center Γ p c
    | inr c =>
      cases y with
      | inl p =>
        obtain ⟨U, V, hU, hV, hp, hc, hd⟩ := separate_old_center Γ p c
        exact ⟨V, U, hV, hU, hc, hp, hd.symm⟩
      | inr d =>
        have hcd : c ≠ d := by intro h; cases h; exact hxy rfl
        exact ⟨Set.range (centerChart Γ c), Set.range (centerChart Γ d),
          (centerChart_isOpenEmbedding Γ c).isOpen_range,
          (centerChart_isOpenEmbedding Γ d).isOpen_range,
          (newPoint_mem_center_range Γ c c).mpr rfl,
          (newPoint_mem_center_range Γ d d).mpr rfl,
          centerChart_ranges_disjoint Γ c d hcd⟩

end WP.V5.Local.ConformalWitness.FilledComplex
