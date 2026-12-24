import Papers.WP.Proof.Geometry.FiniteDirichletCuspLifts
import Papers.WP.Proof.Geometry.CompactCuspLowStrips
import Papers.WP.Proof.Geometry.ActualDirichletHighTail

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicCusps

namespace WP.Geometry.HyperbolicDirichlet

/-- For the exact finite collection of real lifts meeting D, choose the
already proved actual high-tail data. All low strips and the same compact
Dirichlet core lie in one constructed compact subset of one actual ball.
Only the resulting high horoballs remain outside that ball. -/
theorem exists_compact_low_cusp_cover (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤)
    (o : ℍ) (ho : OrbitSurface.projection Γ o ∈ deepParabolicTruncation Γ (1 / 8)) :
    ∃ (P : finiteMeetingPrimitiveLifts Γ hf o ho → SL(2, ℝ))
      (q Y : finiteMeetingPrimitiveLifts Γ hf o ho → ℝ)
      (Fhigh : finiteMeetingPrimitiveLifts Γ hf o ho → Finset Γ),
      (∀ i, q i ≠ 0 ∧
        (inFrame (P i) (i : Γ) = unipotent (q i) ∨
          inFrame (P i) (i : Γ) = -unipotent (q i)) ∧
        |q i| / (2 * Real.sinh (1 / 8)) < Y i ∧
        ∀ z : ℍ, Y i < ((P i)⁻¹ • z).im →
          (z ∈ dirichletCell Γ o ↔ ∀ a ∈ Fhigh i, dist z o ≤ dist z (a • o))) ∧
      ∃ K : Set ℍ, IsCompact K ∧ ∃ R : ℝ, 0 < R ∧ K ⊆ closedBall o R ∧
        actualCoreLift Γ o ⊆ K ∧
        (∀ i : finiteMeetingPrimitiveLifts Γ hf o ho,
          dirichletCell Γ o ∩ closedCuspLift Γ i ∩
            {z : ℍ | ((P i)⁻¹ • z).im ≤ Y i} ⊆ K) ∧
        dirichletCell Γ o ⊆ K ∪ ⋃ i : finiteMeetingPrimitiveLifts Γ hf o ho,
          {z : ℍ | Y i < ((P i)⁻¹ • z).im} := by
  classical
  let S := finiteMeetingPrimitiveLifts Γ hf o ho
  have hdata (i : S) := exists_primitive_dirichlet_high_tail_facets Γ o ho i.val
    ((mem_finiteMeetingPrimitiveLifts Γ hf o ho i.val).mp i.property).1
  choose P q hq hform Y hY Fhigh hfacets using hdata
  let K := actualCoreLift Γ o ∪ ⋃ i : S, cuspLowRectangle (P i) (q i) o (Y i)
  have hK : IsCompact K := (isCompact_actualCoreLift Γ hf o).union
    (isCompact_iUnion (fun i => isCompact_cuspLowRectangle (P i) (q i) o (Y i)))
  obtain ⟨R, hR, hKR⟩ := hK.isBounded.subset_closedBall_lt 0 o
  refine ⟨P, q, Y, Fhigh, (fun i => ⟨hq i, hform i, hY i, hfacets i⟩), K, hK,
    R, hR, hKR, (fun _ hz => Or.inl hz), ?_, ?_⟩
  · intro i z hz
    exact Or.inr (mem_iUnion.mpr ⟨i, cell_closedCusp_low_subset_rectangle Γ
      (P i) i (q i) (hq i) (hform i) o (Y i) hz⟩)
  · intro z hzD
    by_cases hzC : OrbitSurface.projection Γ z ∈ deepParabolicTruncation Γ (1 / 8)
    · exact Or.inl (Or.inl ⟨hzD, hzC⟩)
    · have hzthin : OrbitSurface.projection Γ z ∈ parabolicThinPart Γ (1 / 8) :=
        not_not.mp hzC
      obtain ⟨γ, hγ, hzγ⟩ := exists_primitive_small_mover_at_lift Γ (1 / 8) z hzthin
      have hzH : z ∈ closedCuspLift Γ γ := by
        change dist z ((γ : SL(2, ℝ)) • z) ≤ 1 / 4
        change dist z ((γ : SL(2, ℝ)) • z) < 2 * (1 / 8) at hzγ
        linarith
      have hγS : γ ∈ S := (mem_finiteMeetingPrimitiveLifts Γ hf o ho γ).mpr
        ⟨hγ, z, hzH, hzD⟩
      let i : S := ⟨γ, hγS⟩
      by_cases hhigh : Y i < ((P i)⁻¹ • z).im
      · exact Or.inr (mem_iUnion.mpr ⟨i, hhigh⟩)
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨i,
          cell_closedCusp_low_subset_rectangle Γ (P i) γ (q i) (hq i) (hform i)
            o (Y i) ⟨⟨hzD, hzH⟩, le_of_not_gt hhigh⟩⟩))

end WP.Geometry.HyperbolicDirichlet
