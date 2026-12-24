import Papers.WP.Proof.Geometry.ActualCoreInwardCuspCollars
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric Topology
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

namespace WP.Geometry.HyperbolicCusps

/-- Normal-first coordinates on the genuine two-dimensional Euclidean half-space. -/
def normalFirstHalfPlane : ℝ × Ici (0 : ℝ) ≃ₜ EuclideanHalfSpace 2 where
  toFun p := ⟨WithLp.toLp 2 ![p.2.val, p.1], p.2.property⟩
  invFun v := (v.val 1, ⟨v.val 0, v.property⟩)
  left_inv p := rfl
  right_inv v := by
    apply Subtype.ext
    apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
    funext i
    fin_cases i <;> rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The half-open inward interval is open inside the true closed half-line. -/
def inwardIntervalInclusion (η : ℝ) : Ico (0 : ℝ) η → Ici (0 : ℝ) :=
  fun t => ⟨t.val, t.property.1⟩

theorem inwardIntervalInclusion_isOpenEmbedding (η : ℝ) :
    IsOpenEmbedding (inwardIntervalInclusion η) := by
  have he : IsEmbedding (inwardIntervalInclusion η) :=
    IsEmbedding.of_comp (continuous_subtype_val.subtype_mk _)
      continuous_subtype_val IsEmbedding.subtypeVal
  refine ⟨he, ?_⟩
  have hr : range (inwardIntervalInclusion η) = {t : Ici (0 : ℝ) | t.val < η} := by
    ext t
    constructor
    · rintro ⟨x, rfl⟩
      exact x.property.2
    · intro ht
      exact ⟨⟨t.val, t.property, ht⟩, rfl⟩
  rw [hr]
  exact isOpen_lt continuous_subtype_val continuous_const

/-- A true angular chart of the signed original circle. Its absolute-period chart change
is explicit, rather than a definitional identification of two normalizers. -/
def actualCuspAngularChart (q : ℝ) (hq : q ≠ 0) (a : ℝ) :
    OpenPartialHomeomorph (AddCircle q) ℝ := by
  letI : Fact (0 < |q|) := ⟨abs_pos.mpr hq⟩
  exact (actualCuspAbsPeriodHomeomorph q hq).symm.toOpenPartialHomeomorph.trans
    (AddCircle.openPartialHomeomorphCoe |q| a).symm

theorem actualCuspAngularChart_cover (q : ℝ) (hq : q ≠ 0) (x : AddCircle q) :
    ∃ a : ℝ, x ∈ (actualCuspAngularChart q hq a).source := by
  let : Fact (0 < |q|) := ⟨abs_pos.mpr hq⟩
  let E := actualCuspAbsPeriodHomeomorph q hq
  let y := (AddCircle.equivIco |q| 0 (E.symm x)).val
  have hy : (y : AddCircle |q|) = E.symm x := AddCircle.coe_equivIco
  let a := y - |q| / 2
  have ha : y ∈ Ioo a (a + |q|) := by
    dsimp [a]
    constructor <;> linarith [abs_pos.mpr hq]
  have hx := (AddCircle.openPartialHomeomorphCoe |q| a).map_source ha
  change (y : AddCircle |q|) ∈ (AddCircle.openPartialHomeomorphCoe |q| a).target at hx
  rw [hy] at hx
  exact ⟨a, ⟨mem_univ _, hx⟩⟩

/-- A native chart on the genuine signed-circle inward collar parameter space. -/
def inwardParameterHalfPlaneChart (q : ℝ) (hq : q ≠ 0) (η : ℝ) (hη : 0 < η) (a : ℝ) :
    OpenPartialHomeomorph (AddCircle q × Ico (0 : ℝ) η) (EuclideanHalfSpace 2) := by
  letI : Nonempty (Ico (0 : ℝ) η) := ⟨⟨0, le_rfl, hη⟩⟩
  exact ((actualCuspAngularChart q hq a).prod
    ((inwardIntervalInclusion_isOpenEmbedding η).toOpenPartialHomeomorph
      (inwardIntervalInclusion η))).transHomeomorph normalFirstHalfPlane

@[simp] theorem inwardParameterHalfPlaneChart_normal
    (q : ℝ) (hq : q ≠ 0) (η : ℝ) (hη : 0 < η) (a : ℝ)
    (p : AddCircle q × Ico (0 : ℝ) η) :
    (inwardParameterHalfPlaneChart q hq η hη a p).val 0 = p.2.val := rfl

theorem inwardParameterHalfPlaneChart_cover (q : ℝ) (hq : q ≠ 0)
    (η : ℝ) (hη : 0 < η) (p : AddCircle q × Ico (0 : ℝ) η) :
    ∃ a : ℝ, p ∈ (inwardParameterHalfPlaneChart q hq η hη a).source := by
  obtain ⟨a, ha⟩ := actualCuspAngularChart_cover q hq p.1
  exact ⟨a, ha, mem_univ _⟩

end WP.Geometry.HyperbolicCusps

namespace WP.Geometry.HyperbolicCusps

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hf : OrbitSurface.area Γ univ ≠ ⊤) (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ)
    (P : SL(2, ℝ)) (q : ℝ)
    (hform : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q) (hq : q ≠ 0)
    (δ : ℝ) (hδ : 0 < δ) (hsmall : δ < 1 / 4)

include hf in
/-- The entire native collar has zero inward parameter exactly on the original ambient
frontier, rather than merely on a label assigned to its parameter space. -/
theorem actualCoreInwardCuspCollar_frontier_iff
    (p : AddCircle q × Ico (0 : ℝ) (actualInwardCuspWidth q δ)) :
    (actualCoreInwardCuspCollar Γ γ hγ P q hform hq δ hδ hsmall p).val ∈
        frontier (deepParabolicTruncation Γ δ) ↔ p.2.val = 0 := by
  let c : ParabolicCuspClass Γ := Quotient.mk _ ⟨γ, hγ⟩
  let zero (x : AddCircle q) : AddCircle q × Ico (0 : ℝ) (actualInwardCuspWidth q δ) :=
    (x, ⟨0, le_rfl, actualInwardCuspWidth_pos q hq δ hδ hsmall⟩)
  constructor
  · intro hp
    obtain ⟨d, hd⟩ := mem_iUnion.mp
      ((actualCoreFrontier_eq_cuspClass_frontiers Γ hf δ hδ hsmall).subset hp)
    have hdquarter := closure_cuspClassRegionAt_subset_quarter Γ δ hδ hsmall d
      (frontier_subset_closure hd)
    have hcquarter := actualCoreInwardCuspCollar_mem_quarter Γ γ hγ P q hform hq δ hδ hsmall p
    have hdc : d = c := by
      by_contra hh
      exact disjoint_left.mp (cuspClassQuarterRegions_pairwiseDisjoint Γ hh) hdquarter hcquarter
    rw [hdc] at hd
    change _ ∈ frontier (cuspRegion Γ δ γ) at hd
    rw [← range_actualCoreInwardCuspCollar_zero Γ γ hγ P q hform hq δ hδ hsmall] at hd
    obtain ⟨x, hx⟩ := hd
    have hparam : zero x = p :=
      (actualCoreInwardCuspCollar_isOpenEmbedding Γ γ hγ P q hform hq δ hδ hsmall).injective
        (Subtype.ext hx)
    exact (congrArg (fun z => z.2.val) hparam).symm
  · intro hp
    have heq : p = zero p.1 := Prod.ext rfl (Subtype.ext hp)
    rw [heq, actualCoreFrontier_eq_cuspClass_frontiers Γ hf δ hδ hsmall]
    apply mem_iUnion.mpr
    refine ⟨c, ?_⟩
    change _ ∈ frontier (cuspRegion Γ δ γ)
    rw [← range_actualCoreInwardCuspCollar_zero Γ γ hγ P q hform hq δ hδ hsmall]
    exact mem_range_self p.1

/-- The actual cusp-collar chart on the same subtype core. -/
def actualCoreCollarHalfPlaneChart (a : ℝ) :
    OpenPartialHomeomorph (deepParabolicTruncation Γ δ) (EuclideanHalfSpace 2) :=
  (inwardParameterHalfPlaneChart q hq (actualInwardCuspWidth q δ)
    (actualInwardCuspWidth_pos q hq δ hδ hsmall) a).lift_openEmbedding
      (actualCoreInwardCuspCollar_isOpenEmbedding Γ γ hγ P q hform hq δ hδ hsmall)

@[simp] theorem actualCoreCollarHalfPlaneChart_normal (a : ℝ)
    (p : AddCircle q × Ico (0 : ℝ) (actualInwardCuspWidth q δ)) :
    (actualCoreCollarHalfPlaneChart Γ γ hγ P q hform hq δ hδ hsmall a
      (actualCoreInwardCuspCollar Γ γ hγ P q hform hq δ hδ hsmall p)).val 0 = p.2.val := by
  rw [actualCoreCollarHalfPlaneChart, OpenPartialHomeomorph.lift_openEmbedding_apply]
  rfl

include hf in
theorem actualCoreCollarHalfPlaneChart_zero_iff (a : ℝ) (r : deepParabolicTruncation Γ δ)
    (hr : r ∈ (actualCoreCollarHalfPlaneChart Γ γ hγ P q hform hq δ hδ hsmall a).source) :
    (actualCoreCollarHalfPlaneChart Γ γ hγ P q hform hq δ hδ hsmall a r).val 0 = 0 ↔
      r.val ∈ frontier (deepParabolicTruncation Γ δ) := by
  obtain ⟨p, _hp, rfl⟩ := hr
  rw [actualCoreCollarHalfPlaneChart_normal]
  exact (actualCoreInwardCuspCollar_frontier_iff Γ hf γ hγ P q hform hq δ hδ hsmall p).symm

theorem actualCoreCollarHalfPlaneChart_cover (r : deepParabolicTruncation Γ δ)
    (hr : r.val ∈ frontier (cuspRegion Γ δ γ)) :
    ∃ a : ℝ, r ∈ (actualCoreCollarHalfPlaneChart Γ γ hγ P q hform hq δ hδ hsmall a).source := by
  rw [← range_actualCoreInwardCuspCollar_zero Γ γ hγ P q hform hq δ hδ hsmall] at hr
  obtain ⟨x, hx⟩ := hr
  let p : AddCircle q × Ico (0 : ℝ) (actualInwardCuspWidth q δ) :=
    (x, ⟨0, le_rfl, actualInwardCuspWidth_pos q hq δ hδ hsmall⟩)
  obtain ⟨a, ha⟩ := inwardParameterHalfPlaneChart_cover q hq (actualInwardCuspWidth q δ)
    (actualInwardCuspWidth_pos q hq δ hδ hsmall) p
  exact ⟨a, p, ha, Subtype.ext hx⟩

end WP.Geometry.HyperbolicCusps
