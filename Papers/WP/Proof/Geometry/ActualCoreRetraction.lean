import Papers.WP.Proof.Geometry.CuspClassDeformations
import Papers.WP.Proof.Topology.FiniteSupportedDeformations

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric Topology unitInterval

namespace WP.Geometry.HyperbolicCusps
open HyperbolicModel
open WP.Topology.FiniteSupportedDeformations

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (hf : OrbitSurface.area Γ univ ≠ ⊤)
include hf

/-- Enumerate exactly the existing original cusp classes, using their proved
finiteness under the original actual finite-area premise. -/
def actualCuspEnumeration : List (ParabolicCuspClass Γ) := by
  classical
  letI := finite_parabolicCuspClass Γ hf
  letI := Fintype.ofFinite (ParabolicCuspClass Γ)
  exact Finset.univ.toList

@[simp] theorem mem_actualCuspEnumeration (c : ParabolicCuspClass Γ) :
    c ∈ actualCuspEnumeration Γ hf := by
  classical
  unfold actualCuspEnumeration
  simp

/-- Simultaneously contract the original finite collection of real cusp
tails, always in the same original orbit surface. -/
def actualCoreDeformation : C(I × OrbitSurface Γ, OrbitSurface Γ) :=
  compose (cuspClassDeformation Γ (1 / 8) (by norm_num) (by norm_num))
    (actualCuspEnumeration Γ hf)

theorem actualCoreDeformation_zero (p : OrbitSurface Γ) :
    actualCoreDeformation Γ hf (0, p) = p :=
  compose_zero _ (fun c x => cuspClassDeformation_zero Γ (1 / 8)
    (by norm_num) (by norm_num) c x) _ p

theorem actualCoreDeformation_fixed (t : I) (p : OrbitSurface Γ)
    (hp : p ∈ deepParabolicTruncation Γ (1 / 8)) :
    actualCoreDeformation Γ hf (t, p) = p := by
  apply compose_fixed _ (cuspClassRegionAt Γ (1 / 8))
    (fun c t p hp => cuspClassDeformation_fixed Γ (1 / 8)
      (by norm_num) (by norm_num) c t p hp)
  intro c _ hc
  apply hp
  rw [parabolicThinPart_eq_cuspClassRegions]
  exact Set.mem_iUnion.mpr ⟨c, hc⟩

theorem actualCoreDeformation_one_mem (p : OrbitSurface Γ) :
    actualCoreDeformation Γ hf (1, p) ∈ deepParabolicTruncation Γ (1 / 8) := by
  change actualCoreDeformation Γ hf (1, p) ∉ parabolicThinPart Γ (1 / 8)
  rw [parabolicThinPart_eq_cuspClassRegions]
  intro hh
  obtain ⟨c, hc⟩ := Set.mem_iUnion.mp hh
  have hn := compose_one_avoids _ (cuspClassRegionAt Γ (1 / 8))
    (fun c p => cuspClassDeformation_one_notMem Γ (1 / 8) (by norm_num) (by norm_num) c p)
    (fun c d hcd t p hp => cuspClassDeformation_preserves_other Γ (1 / 8)
      (by norm_num) (by norm_num) c d hcd t p hp)
    (actualCuspEnumeration Γ hf) c (mem_actualCuspEnumeration Γ hf c) p
  exact hn hc

/-- The explicit continuous retraction onto the exact previously constructed
one-eighth deep truncation, with no replacement compact-core carrier. -/
def actualCoreRetraction : C(OrbitSurface Γ, deepParabolicTruncation Γ (1 / 8)) where
  toFun p := ⟨actualCoreDeformation Γ hf (1, p), actualCoreDeformation_one_mem Γ hf p⟩
  continuous_toFun := ((actualCoreDeformation Γ hf).continuous.comp
    (continuous_const.prodMk continuous_id)).subtype_mk _

def actualCoreInclusion : C(deepParabolicTruncation Γ (1 / 8), OrbitSurface Γ) :=
  ⟨Subtype.val, continuous_subtype_val⟩

@[simp] theorem actualCoreRetraction_fixed (p : deepParabolicTruncation Γ (1 / 8)) :
    actualCoreRetraction Γ hf p.val = p := by
  apply Subtype.ext
  exact actualCoreDeformation_fixed Γ hf 1 p.val p.property

theorem actualCoreRetraction_surjective : Function.Surjective (actualCoreRetraction Γ hf) := by
  intro p
  exact ⟨p.val, actualCoreRetraction_fixed Γ hf p⟩

/-- The actual deformation fixes the original compact core pointwise for
the whole unit interval: a strong deformation retraction, not only a map
with the correct endpoint. -/
def actualCoreStrongDeformation :
    (ContinuousMap.id (OrbitSurface Γ)).HomotopyRel
      ((actualCoreInclusion Γ).comp (actualCoreRetraction Γ hf))
      (deepParabolicTruncation Γ (1 / 8)) where
  toContinuousMap := actualCoreDeformation Γ hf
  map_zero_left := actualCoreDeformation_zero Γ hf
  map_one_left _ := rfl
  prop' t p hp := actualCoreDeformation_fixed Γ hf t p hp

/-- The same original surface and the same original compact core are
homotopy equivalent via the actual retraction and the original inclusion. -/
def actualCoreHomotopyEquiv :
    ContinuousMap.HomotopyEquiv (OrbitSurface Γ) (deepParabolicTruncation Γ (1 / 8)) where
  toFun := actualCoreRetraction Γ hf
  invFun := actualCoreInclusion Γ
  left_inv := ⟨(actualCoreStrongDeformation Γ hf).toHomotopy.symm⟩
  right_inv := by
    have heq : (actualCoreRetraction Γ hf).comp (actualCoreInclusion Γ) =
        ContinuousMap.id (deepParabolicTruncation Γ (1 / 8)) := by
      apply ContinuousMap.ext
      intro p
      exact actualCoreRetraction_fixed Γ hf p
    rw [heq]

/-- Nonemptiness is proved by retracting an actual quotient point. -/
theorem nonempty_actualCore : (deepParabolicTruncation Γ (1 / 8)).Nonempty :=
  ⟨actualCoreRetraction Γ hf (OrbitSurface.projection Γ UpperHalfPlane.I),
    (actualCoreRetraction Γ hf (OrbitSurface.projection Γ UpperHalfPlane.I)).property⟩

/-- Road-connectedness comes from the actual upper-half-plane quotient and
the actual surjective continuous retraction. No connectivity is assumed. -/
theorem pathConnectedSpace_actualCore :
    PathConnectedSpace (deepParabolicTruncation Γ (1 / 8)) := by
  let : PathConnectedSpace ℍ := horizontalCoordinates.symm.pathConnectedSpace
  let : PathConnectedSpace (OrbitSurface Γ) :=
    (OrbitSurface.projection_surjective Γ).pathConnectedSpace (OrbitSurface.continuous_projection Γ)
  exact (actualCoreRetraction_surjective Γ hf).pathConnectedSpace
    (actualCoreRetraction Γ hf).continuous

theorem isPathConnected_actualCore : IsPathConnected (deepParabolicTruncation Γ (1 / 8)) := by
  exact isPathConnected_iff_pathConnectedSpace.mpr (pathConnectedSpace_actualCore Γ hf)

theorem isConnected_actualCore : IsConnected (deepParabolicTruncation Γ (1 / 8)) :=
  (isPathConnected_actualCore Γ hf).isConnected

/-- Compactness, nonemptiness and actual path-connectedness hold together
for the exact original one-eighth truncation. No finite-type conclusion is made. -/
theorem actualCore_compact_nonempty_pathConnected :
    IsCompact (deepParabolicTruncation Γ (1 / 8)) ∧
      IsPathConnected (deepParabolicTruncation Γ (1 / 8)) :=
  ⟨isCompact_deepParabolicTruncation Γ hf (1 / 8) (by norm_num),
    isPathConnected_actualCore Γ hf⟩

end WP.Geometry.HyperbolicCusps
