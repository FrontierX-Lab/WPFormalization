import Papers.WP.Proof.Local.ConformalWitness.FiniteCuspCap.FiniteCompletion

noncomputable section
open Set Complex Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.FiniteCuspCap
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FilledComplex

/-- Actual linear rescaling from the standard CLOSED unit complex disk. -/
def closedParameterDiskScale (a : ℝ) (ha : 0 < a) :
    ClosedParameterDisk 1 ≃ₜ ClosedParameterDisk a :=
  (Homeomorph.smul (Units.mk0 a (ne_of_gt ha)) : ℂ ≃ₜ ℂ).subtype fun z => by
    change ‖z‖ ≤ 1 ↔ ‖a • z‖ ≤ a
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    constructor
    · intro hz
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hz ha.le
    · intro hz
      exact (mul_le_mul_iff_right₀ ha).mp (by simpa only [mul_one, mul_comm] using hz)

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- A genuine standard closed disk embedded at the original cusp center. -/
def unitClosedCenterDisk (c : ParabolicCuspClass Γ) (a : ℝ)
    (ha0 : 0 < a) (ha : a < fillRadius) : ClosedParameterDisk 1 → FilledPoint Γ :=
  closedCenterDisk Γ c a ha ∘ closedParameterDiskScale a ha0

theorem unitClosedCenterDisk_isClosedEmbedding (c : ParabolicCuspClass Γ) (a : ℝ)
    (ha0 : 0 < a) (ha : a < fillRadius) :
    IsClosedEmbedding (unitClosedCenterDisk Γ c a ha0 ha) :=
  (closedCenterDisk_isClosedEmbedding Γ c a ha).comp
    (closedParameterDiskScale a ha0).isClosedEmbedding

theorem range_unitClosedCenterDisk (c : ParabolicCuspClass Γ) (a : ℝ)
    (ha0 : 0 < a) (ha : a < fillRadius) :
    Set.range (unitClosedCenterDisk Γ c a ha0 ha) =
      oldPoint Γ '' (classDiskMap Γ fillCut fillCut_pos c ''
        {w : PuncturedDisk fillRadius | ‖w.val‖ ≤ a}) ∪ {newPoint Γ c} := by
  have hr : Set.range (unitClosedCenterDisk Γ c a ha0 ha) =
      Set.range (closedCenterDisk Γ c a ha) := by
    exact (closedParameterDiskScale a ha0).surjective.range_comp _
  rw [hr, range_closedCenterDisk Γ c a ha0.le ha]

/-- The SAME literal finite completion is covered by the original truncation
and actual unit disks, keeping the finite gluing rather than redefining it. -/
theorem filledCompletion_eq_unit_disks (K : Set (OrbitSurface Γ))
    (F : Finset (ParabolicCuspClass Γ)) (a : ℝ) (ha0 : 0 < a) (ha : a < fillRadius) :
    filledCompletion Γ K F a ha =
      oldPoint Γ '' K ∪ ⋃ c ∈ F, Set.range (unitClosedCenterDisk Γ c a ha0 ha) := by
  apply congrArg (fun S : Set (FilledPoint Γ) => oldPoint Γ '' K ∪ S)
  apply Set.iUnion_congr
  intro c
  apply Set.iUnion_congr
  intro _hc
  rw [range_unitClosedCenterDisk Γ c a ha0 ha, range_closedCenterDisk Γ c a ha0.le ha]

end WP.V5.Local.ConformalWitness.FiniteCuspCap
