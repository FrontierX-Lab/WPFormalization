import Papers.WP.Proof.Geometry.CuspProjectionArea

/-! A physical vertical projection is jointly measurable across every
countable disjoint family of original cusp charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Geometry.HyperbolicCusps

open Set MeasureTheory Function HyperbolicModel
open scoped UpperHalfPlane MatrixGroups

/-- Construct the single vertical retraction used in (21.1) from its
physical embedded unit cusp charts. Measurability and simultaneous
compatibility follow from the actual disjoint charts. -/
theorem exists_actual_unit_cusp_projection
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    {ι : Type*} [Countable ι] (P : ι → SL(2, ℝ))
    (hInj : ∀ i, InjOn (OrbitSurface.projection Γ)
      ((fun z : ℍ => P i • z) '' horoballStrip 1 1))
    (hDis : Pairwise (Disjoint on
      (fun i => OrbitSurface.projection Γ '' ((fun z : ℍ => P i • z) '' horoballStrip 1 1)))) :
    let C (i : ι) := OrbitSurface.projection Γ '' ((fun z : ℍ => P i • z) '' horoballStrip 1 1)
    ∃ T : OrbitSurface Γ → OrbitSurface Γ,
      Measurable T ∧
      (∀ i z, z ∈ horoballStrip 1 1 →
        T (OrbitSurface.projection Γ (P i • z)) =
          physicalHorocyclePoint Γ (P i) 1 (by norm_num) z.re) ∧
      (∀ x, (∀ i, x ∉ C i) → T x = x) ∧
      Measure.map T (OrbitSurface.area Γ) =
        (OrbitSurface.area Γ).restrict (⋃ i, C i)ᶜ +
          Measure.sum (fun i => physicalHorocycleArclength Γ (P i) 1 1 (by norm_num)) := by
  dsimp only
  let S := horoballStrip 1 1
  let c (i : ι) (z : ℍ) := OrbitSurface.projection Γ (P i • z)
  let C (i : ι) := c i '' S
  let a (i : ι) := physicalHorocyclePoint Γ (P i) 1 (by norm_num)
  let p (x : ι × S) := c x.1 x.2.val
  let f (x : ι × S) := a x.1 x.2.val.re
  let T : OrbitSurface Γ → OrbitSurface Γ := Function.extend p f id
  have hC (i : ι) : Continuous (c i) :=
    (OrbitSurface.continuous_projection Γ).comp (continuous_const_smul (P i))
  have hCin (i : ι) : InjOn (c i) S := by
    intro z hz w hw hzw
    exact (isometry_smul ℍ (P i)).injective
      (hInj i ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩ hzw)
  have hPi : Injective p := by
    rintro ⟨i, z⟩ ⟨j, w⟩ he
    have hij : i = j := by
      by_contra hne
      exact (Set.disjoint_left.mp (hDis hne))
        ⟨P i • z.val, ⟨z.val, z.property, rfl⟩, rfl⟩
        ⟨P j • w.val, ⟨w.val, w.property, rfl⟩, he.symm⟩
    subst j
    exact congrArg (i, ·) (Subtype.ext (hCin i z.property w.property he))
  have hT (i : ι) (z : ℍ) (hz : z ∈ S) : T (c i z) = a i z.re :=
    hPi.extend_apply f id (i, ⟨z, hz⟩)
  have hTi (x : OrbitSurface Γ) (hx : ∀ i, x ∉ C i) : T x = x := by
    exact Function.extend_apply' f id x (by
      rintro ⟨⟨i, z⟩, he⟩
      exact hx i ⟨z.val, z.property, he⟩)
  have hTmeas : Measurable T := by
    intro V hV
    have hDec : T ⁻¹' V = (V ∩ (⋃ i, C i)ᶜ) ∪
        (⋃ i, c i '' (S ∩ (a i ∘ UpperHalfPlane.re) ⁻¹' V)) := by
      ext x
      constructor
      · intro hx
        by_cases hxc : x ∈ ⋃ i, C i
        · right
          obtain ⟨i, z, hz, he⟩ := mem_iUnion.mp hxc
          refine mem_iUnion.mpr ⟨i, z, ⟨hz, ?_⟩, he⟩
          rw [mem_preimage, Function.comp_apply, ← hT i z hz, he]
          exact hx
        · left
          refine ⟨?_, hxc⟩
          have hid := hTi x fun i hi => hxc (mem_iUnion.mpr ⟨i, hi⟩)
          exact hid ▸ hx
      · rintro (⟨hv, hxc⟩ | hxc)
        · change T x ∈ V
          rwa [hTi x (fun i hi => hxc (mem_iUnion.mpr ⟨i, hi⟩))]
        · obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.mp hxc
          change T (c i z) ∈ V
          rw [hT i z hz.1]
          exact hz.2
    rw [hDec]
    refine (hV.inter (MeasurableSet.iUnion (fun i => ?_)).compl).union
      (MeasurableSet.iUnion (fun i => ?_))
    · exact (measurableSet_horoballStrip 1 1).image_of_continuousOn_injOn
        (hC i).continuousOn (hCin i)
    · have hPre := ((continuous_physicalHorocyclePoint Γ (P i) 1 (by norm_num)).measurable.comp
        UpperHalfPlane.continuous_re.measurable) hV
      exact ((measurableSet_horoballStrip 1 1).inter hPre).image_of_continuousOn_injOn
        (hC i).continuousOn ((hCin i).mono inter_subset_left)
  have hTi' (x : OrbitSurface Γ)
      (hx : ∀ i, x ∉ OrbitSurface.projection Γ '' ((fun z : ℍ => P i • z) '' horoballStrip 1 1)) :
      T x = x := by
    apply hTi
    intro i
    rintro ⟨z, hz, he⟩
    exact hx i ⟨P i • z, ⟨z, hz, rfl⟩, he⟩
  exact ⟨T, hTmeas, hT, hTi', projected_unit_cusp_area Γ P hInj hDis T hTmeas hT hTi'⟩

end WP.Geometry.HyperbolicCusps
