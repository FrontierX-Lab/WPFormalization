import Papers.WP.Proof.Geometry.ActualCoreRetraction
import Papers.WP.Proof.Geometry.DirichletCompactLift

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric Topology unitInterval

namespace WP.Geometry.HyperbolicCusps
open HyperbolicModel WP.Topology.FiniteSupportedDeformations

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (hf : OrbitSurface.area Γ univ ≠ ⊤) (δ : ℝ) (hδ : 0 < δ) (hquarter : δ < 1 / 4)

/-- The original finite family of actual cusp deformations at the actual depth δ. -/
def actualCoreDeformationAtDepth : C(I × OrbitSurface Γ, OrbitSurface Γ) :=
  compose (cuspClassDeformation Γ δ hδ hquarter) (actualCuspEnumeration Γ hf)

theorem actualCoreDeformationAtDepth_zero (p : OrbitSurface Γ) :
    actualCoreDeformationAtDepth Γ hf δ hδ hquarter (0, p) = p :=
  compose_zero _ (fun c x => cuspClassDeformation_zero Γ δ hδ hquarter c x) _ p

theorem actualCoreDeformationAtDepth_fixed (t : I) (p : OrbitSurface Γ)
    (hp : p ∈ deepParabolicTruncation Γ δ) :
    actualCoreDeformationAtDepth Γ hf δ hδ hquarter (t, p) = p := by
  apply compose_fixed _ (cuspClassRegionAt Γ δ)
    (fun c t p hp => cuspClassDeformation_fixed Γ δ hδ hquarter c t p hp)
  intro c _ hc
  apply hp
  rw [parabolicThinPart_eq_cuspClassRegions]
  exact mem_iUnion.mpr ⟨c, hc⟩

theorem actualCoreDeformationAtDepth_one_mem (p : OrbitSurface Γ) :
    actualCoreDeformationAtDepth Γ hf δ hδ hquarter (1, p) ∈ deepParabolicTruncation Γ δ := by
  change actualCoreDeformationAtDepth Γ hf δ hδ hquarter (1, p) ∉ parabolicThinPart Γ δ
  rw [parabolicThinPart_eq_cuspClassRegions]
  intro hp
  obtain ⟨c, hc⟩ := mem_iUnion.mp hp
  have hn := compose_one_avoids _ (cuspClassRegionAt Γ δ)
    (fun c p => cuspClassDeformation_one_notMem Γ δ hδ hquarter c p)
    (fun c d hcd t p hp => cuspClassDeformation_preserves_other Γ δ hδ hquarter c d hcd t p hp)
    (actualCuspEnumeration Γ hf) c (mem_actualCuspEnumeration Γ hf c) p
  exact hn hc

def actualCoreRetractionAtDepth : C(OrbitSurface Γ, deepParabolicTruncation Γ δ) where
  toFun p := ⟨actualCoreDeformationAtDepth Γ hf δ hδ hquarter (1, p),
    actualCoreDeformationAtDepth_one_mem Γ hf δ hδ hquarter p⟩
  continuous_toFun := ((actualCoreDeformationAtDepth Γ hf δ hδ hquarter).continuous.comp
    (continuous_const.prodMk continuous_id)).subtype_mk _

def actualCoreInclusionAtDepth : C(deepParabolicTruncation Γ δ, OrbitSurface Γ) :=
  ⟨Subtype.val, continuous_subtype_val⟩

@[simp] theorem actualCoreRetractionAtDepth_fixed (p : deepParabolicTruncation Γ δ) :
    actualCoreRetractionAtDepth Γ hf δ hδ hquarter p.val = p := by
  apply Subtype.ext
  exact actualCoreDeformationAtDepth_fixed Γ hf δ hδ hquarter 1 p.val p.property

/-- A strong deformation on the same original orbit surface, fixing the exact actual core. -/
def actualCoreStrongDeformationAtDepth :
    (ContinuousMap.id (OrbitSurface Γ)).HomotopyRel
      ((actualCoreInclusionAtDepth Γ δ).comp (actualCoreRetractionAtDepth Γ hf δ hδ hquarter))
      (deepParabolicTruncation Γ δ) where
  toContinuousMap := actualCoreDeformationAtDepth Γ hf δ hδ hquarter
  map_zero_left := actualCoreDeformationAtDepth_zero Γ hf δ hδ hquarter
  map_one_left _ := rfl
  prop' t p hp := actualCoreDeformationAtDepth_fixed Γ hf δ hδ hquarter t p hp

def actualCoreHomotopyEquivAtDepth :
    ContinuousMap.HomotopyEquiv (OrbitSurface Γ) (deepParabolicTruncation Γ δ) where
  toFun := actualCoreRetractionAtDepth Γ hf δ hδ hquarter
  invFun := actualCoreInclusionAtDepth Γ δ
  left_inv := ⟨(actualCoreStrongDeformationAtDepth Γ hf δ hδ hquarter).toHomotopy.symm⟩
  right_inv := by
    have heq : (actualCoreRetractionAtDepth Γ hf δ hδ hquarter).comp
        (actualCoreInclusionAtDepth Γ δ) = ContinuousMap.id (deepParabolicTruncation Γ δ) := by
      apply ContinuousMap.ext
      intro p
      exact actualCoreRetractionAtDepth_fixed Γ hf δ hδ hquarter p
    rw [heq]

/-- The actual depth-δ core and the original eighth core are homotopy equivalent through
actual retractions of their same original surface; no annulus/interface premise is added. -/
def actualCoreDepthEighthHomotopyEquiv :
    ContinuousMap.HomotopyEquiv (deepParabolicTruncation Γ δ)
      (deepParabolicTruncation Γ (1 / 8)) :=
  (actualCoreHomotopyEquivAtDepth Γ hf δ hδ hquarter).symm.trans (actualCoreHomotopyEquiv Γ hf)

end WP.Geometry.HyperbolicCusps

namespace WP.Geometry.HyperbolicDirichlet
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel

/-- The true upstairs lift of the original depth-δ core, rather than a new model carrier. -/
def actualTruncatedCell (Γ : Subgroup SL(2, ℝ)) (o : ℍ) (δ : ℝ) : Set ℍ :=
  dirichletLift Γ o (deepParabolicTruncation Γ δ)

theorem isCompact_actualTruncatedCell (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (δ : ℝ) (hδ : 0 < δ) :
    IsCompact (actualTruncatedCell Γ o δ) :=
  isCompact_dirichletLift Γ o _ (isCompact_deepParabolicTruncation Γ hf δ hδ)

end WP.Geometry.HyperbolicDirichlet
