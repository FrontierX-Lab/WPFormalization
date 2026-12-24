import Papers.WP.Proof.Local.ConformalWitness.FilledComplex.Hausdorff

noncomputable section
open Set Complex Topology
open scoped UpperHalfPlane MatrixGroups Manifold ContDiff

namespace WP.V5.Local.ConformalWitness.FilledComplex
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Local.ConformalWitness.CuspDiskFamily

instance fillDiskNonempty : Nonempty FillDisk :=
  ⟨⟨0, by simpa only [norm_zero] using cuspDiskRadius_pos fillCut⟩⟩

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

local instance oldQuotientConnected : ConnectedSpace (OrbitSurface Γ) :=
  (OrbitSurface.projection_surjective Γ).connectedSpace (OrbitSurface.continuous_projection Γ)

/-- Every real new center is approached by original points in its actual
disk chart. No isolated/discrete-sum topology is used for the filling. -/
theorem denseRange_oldPoint : DenseRange (oldPoint Γ) := by
  apply dense_iff_inter_open.mpr
  intro U hU hne
  obtain ⟨p, hp⟩ := hne
  cases p with
  | inl p => exact ⟨oldPoint Γ p, hp, ⟨p, rfl⟩⟩
  | inr c =>
    let z : FillDisk := ⟨0, by simpa only [norm_zero] using cuspDiskRadius_pos fillCut⟩
    have hz : z ∈ centerChart Γ c ⁻¹' U := by
      change centerChart Γ c z ∈ U
      have he : centerChart Γ c z = newPoint Γ c := by simp [centerChart, z]
      rw [he]
      exact hp
    have hop : IsOpenMap (Subtype.val : FillDisk → ℂ) :=
      (isOpen_lt continuous_norm continuous_const).isOpenMap_subtype_val
    have ho := hop (centerChart Γ c ⁻¹' U)
      ((continuous_centerChart Γ c).isOpen_preimage U hU)
    obtain ⟨v, hv, hv0⟩ := (dense_compl_singleton (0 : ℂ)).inter_open_nonempty _ ho
      ⟨0, z, hz, rfl⟩
    obtain ⟨w, hw, he⟩ := hv
    have hw0 : w.val ≠ 0 := by simpa only [he, Set.mem_compl_iff, Set.mem_singleton_iff] using hv0
    refine ⟨centerChart Γ c w, hw, classDiskMap Γ fillCut fillCut_pos c
      ⟨w.val, hw0, w.property⟩, ?_⟩
    exact (centerChart_puncture Γ c ⟨w.val, hw0, w.property⟩).symm

instance filledConnected : ConnectedSpace (FilledPoint Γ) where
  toPreconnectedSpace := (denseRange_oldPoint Γ).preconnectedSpace (continuous_oldPoint Γ)
  toNonempty := ⟨oldPoint Γ (OrbitSurface.projection Γ UpperHalfPlane.I)⟩

/-- The actual original-Q inclusion as a partial homeomorphism. -/
def oldInclusionPartial : OpenPartialHomeomorph (OrbitSurface Γ) (FilledPoint Γ) :=
  (oldPoint_isOpenEmbedding Γ).toOpenPartialHomeomorph (oldPoint Γ)

/-- The actual center-disk inclusion, with zero included. -/
def centerInclusionPartial (c : ParabolicCuspClass Γ) :
    OpenPartialHomeomorph FillDisk (FilledPoint Γ) :=
  (centerChart_isOpenEmbedding Γ c).toOpenPartialHomeomorph (centerChart Γ c)

/-- The literal complex open-disk inclusion, not an abstract chart model. -/
def diskInclusionPartial : OpenPartialHomeomorph FillDisk ℂ :=
  (isOpen_lt continuous_norm continuous_const).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
    (Subtype.val : FillDisk → ℂ)

def oldFilledChart (p : OrbitSurface Γ) : OpenPartialHomeomorph (FilledPoint Γ) ℂ :=
  (oldInclusionPartial Γ).symm.trans (chartAt ℂ p)

def centerFilledChart (c : ParabolicCuspClass Γ) : OpenPartialHomeomorph (FilledPoint Γ) ℂ :=
  (centerInclusionPartial Γ c).symm.trans diskInclusionPartial

@[simp] theorem oldInclusionPartial_source : (oldInclusionPartial Γ).source = Set.univ := by
  simp only [oldInclusionPartial, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source]

@[simp] theorem oldInclusionPartial_target : (oldInclusionPartial Γ).target = Set.range (oldPoint Γ) := by
  simp only [oldInclusionPartial, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]

@[simp] theorem centerInclusionPartial_source (c : ParabolicCuspClass Γ) :
    (centerInclusionPartial Γ c).source = Set.univ := by
  simp only [centerInclusionPartial, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source]

@[simp] theorem centerInclusionPartial_target (c : ParabolicCuspClass Γ) :
    (centerInclusionPartial Γ c).target = Set.range (centerChart Γ c) := by
  simp only [centerInclusionPartial, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]

@[simp] theorem diskInclusionPartial_source : diskInclusionPartial.source = Set.univ := by
  simp only [diskInclusionPartial, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source]

@[simp] theorem diskInclusionPartial_target :
    diskInclusionPartial.target = {v : ℂ | ‖v‖ < fillRadius} := by
  simp only [diskInclusionPartial, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]
  exact Subtype.range_val

@[simp] theorem oldInclusionPartial_apply (p : OrbitSurface Γ) :
    oldInclusionPartial Γ p = oldPoint Γ p := rfl

@[simp] theorem centerInclusionPartial_apply (c : ParabolicCuspClass Γ) (v : FillDisk) :
    centerInclusionPartial Γ c v = centerChart Γ c v := rfl

@[simp] theorem diskInclusionPartial_apply (v : FillDisk) : diskInclusionPartial v = v.val := rfl

theorem oldFilledChart_mem_source (p : OrbitSurface Γ) :
    oldPoint Γ p ∈ (oldFilledChart Γ p).source := by
  change oldPoint Γ p ∈ (oldInclusionPartial Γ).target ∧
    (oldInclusionPartial Γ).symm (oldPoint Γ p) ∈ (chartAt ℂ p).source
  refine ⟨by rw [oldInclusionPartial_target]; exact ⟨p, rfl⟩, ?_⟩
  have he := (oldInclusionPartial Γ).left_inv (show p ∈ (oldInclusionPartial Γ).source by simp)
  rw [oldInclusionPartial_apply] at he
  rw [he]
  exact mem_chart_source ℂ p

@[simp] theorem centerFilledChart_source (c : ParabolicCuspClass Γ) :
    (centerFilledChart Γ c).source = Set.range (centerChart Γ c) := by
  simp only [centerFilledChart, OpenPartialHomeomorph.trans_source,
    OpenPartialHomeomorph.symm_source, diskInclusionPartial_source,
    preimage_univ, inter_univ, centerInclusionPartial_target]

theorem centerFilledChart_mem_source (c : ParabolicCuspClass Γ) :
    newPoint Γ c ∈ (centerFilledChart Γ c).source := by
  rw [centerFilledChart_source]
  exact (newPoint_mem_center_range Γ c c).mpr rfl

def preferredFilledChart (p : FilledPoint Γ) : OpenPartialHomeomorph (FilledPoint Γ) ℂ :=
  Sum.elim (oldFilledChart Γ) (centerFilledChart Γ) p

/-- A genuine atlas on the ALREADY proved original filling topology. This
constructs charts; smooth compatibility is a separate OWN theorem. -/
instance filledChartedSpace : ChartedSpace ℂ (FilledPoint Γ) where
  atlas := Set.range (oldFilledChart Γ) ∪ Set.range (centerFilledChart Γ)
  chartAt := preferredFilledChart Γ
  mem_chart_source := by
    intro p
    cases p with
    | inl x => exact oldFilledChart_mem_source Γ x
    | inr c => exact centerFilledChart_mem_source Γ c
  chart_mem_atlas := by
    intro p
    cases p with
    | inl x => exact Or.inl ⟨x, rfl⟩
    | inr c => exact Or.inr ⟨c, rfl⟩

end WP.V5.Local.ConformalWitness.FilledComplex
