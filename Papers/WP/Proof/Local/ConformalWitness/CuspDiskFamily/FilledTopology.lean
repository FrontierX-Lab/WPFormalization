import Papers.WP.Proof.Local.ConformalWitness.CuspDiskFamily.ClassCharts

noncomputable section
open Set Complex Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk

/-- Exactly one new point for each ORIGINAL parabolic cusp class. -/
def FilledPoint (Γ : Subgroup SL(2, ℝ)) := OrbitSurface Γ ⊕ ParabolicCuspClass Γ

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

abbrev fillCut : ℝ := 1/8
abbrev fillRadius : ℝ := cuspDiskRadius fillCut
abbrev FillDisk := {v : ℂ // ‖v‖ < fillRadius}

theorem fillCut_pos : 0 < fillCut := by norm_num
theorem fillCut_small : fillCut ≤ 1/4 := by norm_num

def oldPoint (p : OrbitSurface Γ) : FilledPoint Γ := Sum.inl p
def newPoint (c : ParabolicCuspClass Γ) : FilledPoint Γ := Sum.inr c

def punctureInclusion (v : PuncturedDisk fillRadius) : FillDisk := ⟨v.val, v.property.2⟩

def punctureHomeomorph : PuncturedDisk fillRadius ≃ₜ {v : FillDisk // v.val ≠ 0} where
  toFun v := ⟨⟨v.val, v.property.2⟩, v.property.1⟩
  invFun v := ⟨v.val.val, v.property, v.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

theorem punctureInclusion_isOpenEmbedding : IsOpenEmbedding punctureInclusion :=
  ((isOpen_ne.preimage (continuous_subtype_val : Continuous (fun v : FillDisk => v.val))).isOpenEmbedding_subtypeVal).comp punctureHomeomorph.isOpenEmbedding

/-- The center is zero in the SAME complex coordinate, and every nonzero
point is mapped by the fixed actual original class chart. -/
def centerChart (c : ParabolicCuspClass Γ) (v : FillDisk) : FilledPoint Γ :=
  if hv : v.val = 0 then newPoint Γ c else
    oldPoint Γ (classDiskMap Γ fillCut fillCut_pos c ⟨v.val, hv, v.property⟩)

abbrev FilledSource := OrbitSurface Γ ⊕ (Σ _ : ParabolicCuspClass Γ, FillDisk)

def glueMap : FilledSource Γ → FilledPoint Γ :=
  Sum.elim (oldPoint Γ) (fun p => centerChart Γ p.1 p.2)

/-- The final topology of the ACTUAL original Q and actual cusp disk maps.
The sum carrier does not use the disjoint-union topology. -/
instance : TopologicalSpace (FilledPoint Γ) :=
  TopologicalSpace.coinduced (glueMap Γ) inferInstance

theorem isOpen_filled_iff (U : Set (FilledPoint Γ)) :
    IsOpen U ↔ IsOpen (oldPoint Γ ⁻¹' U) ∧
      ∀ c : ParabolicCuspClass Γ, IsOpen (centerChart Γ c ⁻¹' U) := by
  change @IsOpen _ (TopologicalSpace.coinduced (glueMap Γ) _) U ↔ _
  simp only [isOpen_coinduced, isOpen_sum_iff, isOpen_sigma_iff, glueMap]
  rfl

theorem continuous_oldPoint : Continuous (oldPoint Γ) :=
  (continuous_coinduced_rng : Continuous (glueMap Γ)).comp continuous_inl

theorem continuous_centerChart (c : ParabolicCuspClass Γ) : Continuous (centerChart Γ c) :=
  (continuous_coinduced_rng : Continuous (glueMap Γ)).comp
    (continuous_inr.comp continuous_sigmaMk)

theorem centerChart_puncture (c : ParabolicCuspClass Γ) (v : PuncturedDisk fillRadius) :
    centerChart Γ c (punctureInclusion v) = oldPoint Γ (classDiskMap Γ fillCut fillCut_pos c v) := by
  simp [centerChart, punctureInclusion, v.property.1]

theorem centerChart_preimage_old_image (c : ParabolicCuspClass Γ) (U : Set (OrbitSurface Γ)) :
    centerChart Γ c ⁻¹' (oldPoint Γ '' U) =
      punctureInclusion '' ((classDiskMap Γ fillCut fillCut_pos c) ⁻¹' U) := by
  ext v
  by_cases hv : v.val = 0
  · constructor
    · rintro ⟨p, _, hp⟩
      simp [centerChart, hv, oldPoint, newPoint] at hp
    · rintro ⟨w, _, hw⟩
      have he := congrArg Subtype.val hw
      exact (w.property.1 (he.trans hv)).elim
  · constructor
    · rintro ⟨p, hp, he⟩
      have he' : p = classDiskMap Γ fillCut fillCut_pos c ⟨v.val, hv, v.property⟩ := by
        apply (show Function.Injective (oldPoint Γ) from Sum.inl_injective)
        exact he.trans (by simp [centerChart, hv])
      refine ⟨⟨v.val, hv, v.property⟩, ?_, rfl⟩
      change classDiskMap Γ fillCut fillCut_pos c ⟨v.val, hv, v.property⟩ ∈ U
      rwa [← he']
    · rintro ⟨w, hw, he⟩
      refine ⟨classDiskMap Γ fillCut fillCut_pos c w, hw, ?_⟩
      rw [← he, centerChart_puncture]

/-- The original Q retains precisely its existing topology as an OPEN part
of the genuinely filled carrier. -/
theorem oldPoint_isOpenMap : IsOpenMap (oldPoint Γ) := by
  intro U hU
  apply (isOpen_filled_iff Γ _).mpr
  constructor
  · rwa [Set.preimage_image_eq U (show Function.Injective (oldPoint Γ) from Sum.inl_injective)]
  · intro c
    rw [centerChart_preimage_old_image]
    exact punctureInclusion_isOpenEmbedding.isOpenMap _
      ((classDiskMap Γ fillCut fillCut_pos c).continuous.isOpen_preimage U hU)

theorem oldPoint_isOpenEmbedding : IsOpenEmbedding (oldPoint Γ) :=
  .of_continuous_injective_isOpenMap (continuous_oldPoint Γ) Sum.inl_injective
    (oldPoint_isOpenMap Γ)

theorem centerChart_injective (c : ParabolicCuspClass Γ) : Function.Injective (centerChart Γ c) := by
  intro u v h
  by_cases hu : u.val = 0
  · by_cases hv : v.val = 0
    · exact Subtype.ext (hu.trans hv.symm)
    · simp [centerChart, hu, hv, oldPoint, newPoint] at h
  · by_cases hv : v.val = 0
    · simp [centerChart, hu, hv, oldPoint, newPoint] at h
    · have he : classDiskMap Γ fillCut fillCut_pos c ⟨u.val, hu, u.property⟩ =
          classDiskMap Γ fillCut fillCut_pos c ⟨v.val, hv, v.property⟩ := by
        apply (show Function.Injective (oldPoint Γ) from Sum.inl_injective)
        simpa [centerChart, hu, hv] using h
      apply Subtype.ext
      exact congrArg (fun w : PuncturedDisk fillRadius => w.val)
        ((classDiskMap_isOpenEmbedding Γ fillCut fillCut_pos fillCut_small c).injective he)

end WP.V5.Local.ConformalWitness.CuspDiskFamily
