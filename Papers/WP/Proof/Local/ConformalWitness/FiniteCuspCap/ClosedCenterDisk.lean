import Papers.WP.Proof.Local.ConformalWitness.FilledComplex.NativeComplex

noncomputable section
open Set Complex Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.FiniteCuspCap
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FilledComplex

/-- An actual closed complex disk in the fixed original cusp coordinate. -/
abbrev ClosedParameterDisk (a : ℝ) := {z : ℂ // ‖z‖ ≤ a}

instance closedParameterDiskCompact (a : ℝ) : CompactSpace (ClosedParameterDisk a) := by
  have hc : IsCompact {z : ℂ | ‖z‖ ≤ a} := by
    simpa only [Metric.closedBall, dist_zero_right] using (isCompact_closedBall (0 : ℂ) a)
  exact isCompact_iff_compactSpace.mp hc

/-- SAME original center map, restricted to the actual closed smaller disk. -/
def closedCenterDisk (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (c : ParabolicCuspClass Γ) (a : ℝ) (ha : a < fillRadius) :
    ClosedParameterDisk a → FilledPoint Γ :=
  fun v => centerChart Γ c ⟨v.val, lt_of_le_of_lt v.property ha⟩

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

theorem closedCenterDisk_continuous (c : ParabolicCuspClass Γ) (a : ℝ)
    (ha : a < fillRadius) : Continuous (closedCenterDisk Γ c a ha) :=
  (continuous_centerChart Γ c).comp (continuous_subtype_val.subtype_mk _)

theorem closedCenterDisk_injective (c : ParabolicCuspClass Γ) (a : ℝ)
    (ha : a < fillRadius) : Function.Injective (closedCenterDisk Γ c a ha) := by
  intro u v h
  have he := (centerChart_injective Γ c) h
  exact Subtype.ext (congrArg (fun z : FillDisk => z.val) he)

/-- The disk is embedded in the actual filled surface with its original
final topology; compact/T2 proves that its image is genuinely closed. -/
theorem closedCenterDisk_isClosedEmbedding (c : ParabolicCuspClass Γ) (a : ℝ)
    (ha : a < fillRadius) : IsClosedEmbedding (closedCenterDisk Γ c a ha) :=
  (closedCenterDisk_continuous Γ c a ha).isClosedEmbedding (closedCenterDisk_injective Γ c a ha)

theorem isCompact_closedCenterDisk_range (c : ParabolicCuspClass Γ) (a : ℝ)
    (ha : a < fillRadius) : IsCompact (Set.range (closedCenterDisk Γ c a ha)) :=
  isCompact_range (closedCenterDisk_continuous Γ c a ha)

/-- WHOLE image, including its true zero. The nonzero part is the SAME
original q-chart radial tail, not an independently assigned disk. -/
theorem range_closedCenterDisk (c : ParabolicCuspClass Γ) (a : ℝ)
    (ha0 : 0 ≤ a) (ha : a < fillRadius) :
    Set.range (closedCenterDisk Γ c a ha) =
      oldPoint Γ '' (classDiskMap Γ fillCut fillCut_pos c ''
        {w : PuncturedDisk fillRadius | ‖w.val‖ ≤ a}) ∪ {newPoint Γ c} := by
  ext p
  constructor
  · rintro ⟨v, rfl⟩
    by_cases hv : v.val = 0
    · right
      simp only [Set.mem_singleton_iff]
      change centerChart Γ c ⟨v.val, _⟩ = newPoint Γ c
      simp [centerChart, hv]
    · left
      refine ⟨classDiskMap Γ fillCut fillCut_pos c ⟨v.val, hv, lt_of_le_of_lt v.property ha⟩,
        ⟨⟨v.val, hv, lt_of_le_of_lt v.property ha⟩, v.property, rfl⟩, ?_⟩
      exact (centerChart_puncture Γ c ⟨v.val, hv, lt_of_le_of_lt v.property ha⟩).symm
  · rintro (⟨x, ⟨w, hw, rfl⟩, rfl⟩ | hp)
    · refine ⟨⟨w.val, hw⟩, ?_⟩
      exact centerChart_puncture Γ c w
    · rw [Set.mem_singleton_iff] at hp
      subst p
      refine ⟨⟨0, by simpa only [norm_zero] using ha0⟩, ?_⟩
      simp [closedCenterDisk, centerChart]

/-- Exact original-point membership in the glued disk. -/
theorem oldPoint_mem_closedCenterDisk (c : ParabolicCuspClass Γ) (a : ℝ)
    (ha0 : 0 ≤ a) (ha : a < fillRadius) (p : OrbitSurface Γ) :
    oldPoint Γ p ∈ Set.range (closedCenterDisk Γ c a ha) ↔
      p ∈ classDiskMap Γ fillCut fillCut_pos c ''
        {w : PuncturedDisk fillRadius | ‖w.val‖ ≤ a} := by
  rw [range_closedCenterDisk Γ c a ha0 ha]
  simp only [Set.mem_union, Set.mem_image, Set.mem_singleton_iff]
  constructor
  · rintro (⟨x, hx, he⟩ | he)
    · exact (Sum.inl_injective he) ▸ hx
    · cases he
  · intro hp
    exact Or.inl ⟨p, hp, rfl⟩

theorem newPoint_mem_closedCenterDisk (c d : ParabolicCuspClass Γ) (a : ℝ)
    (ha0 : 0 ≤ a) (ha : a < fillRadius) :
    newPoint Γ d ∈ Set.range (closedCenterDisk Γ c a ha) ↔ d = c := by
  rw [range_closedCenterDisk Γ c a ha0 ha]
  simp only [Set.mem_union, Set.mem_image, Set.mem_singleton_iff]
  constructor
  · rintro (⟨x, _, he⟩ | he)
    · cases he
    · exact Sum.inr_injective he
  · intro he
    exact Or.inr (congrArg (newPoint Γ) he)

end WP.V5.Local.ConformalWitness.FiniteCuspCap
