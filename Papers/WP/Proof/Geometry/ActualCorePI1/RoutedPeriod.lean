import Papers.WP.Proof.Geometry.ActualCorePI1.Equivalence

/-! Routing a literal lifted boundary period retains its deck element. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.CorePI1

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain

variable (D : Subgroup SL(2, ℝ)) [DiscreteTopology D] [IsCancelSMul D ℍ]
variable (C : Set ℍ) (hInv : Invariant D C)

/-- A based loop routed through an arbitrary original lifted path has
the genuine primitive period as its based deck element. -/
theorem fundamentalGroupEquiv_routed_projectedLoop (hConv : GeodesicallyConvex C)
    {x y : C} (γ : D) (p : Path x y) (q : Path y (translate D C hInv γ y)) :
    let p₀ := p.map (continuous_restrictedProjection D C)
    fundamentalGroupEquiv D C hInv hConv x (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk ((p₀.trans (projectedLoop D C hInv γ q)).trans p₀.symm))) =
        MulOpposite.op γ := by
  let H : ℍ ≃ₜ ℍ := Homeomorph.smul (γ : SL(2, ℝ))
  let T : C(C, C) := ⟨translate D C hInv γ,
    (H.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let π := continuous_restrictedProjection D C
  let hX := restrictedProjection_smul D C hInv γ x
  let hY := restrictedProjection_smul D C hInv γ y
  let p₀ := p.map π
  let q₀ := q.map π
  let u₀ := (p.symm.map T.continuous).map π
  let α : Path x (translate D C hInv γ x) := (p.trans q).trans (p.symm.map T.continuous)
  have hu : u₀.cast hY.symm hX.symm = p₀.symm := by
    apply Path.ext
    funext t
    change restrictedProjection D C (translate D C hInv γ (p.symm t)) =
      restrictedProjection D C (p.symm t)
    exact restrictedProjection_smul D C hInv γ _
  have hMap : projectedLoop D C hInv γ α =
      (p₀.trans (projectedLoop D C hInv γ q)).trans p₀.symm := by
    change (((p.trans q).trans (p.symm.map T.continuous)).map π).cast rfl hX.symm = _
    rw [Path.map_trans,Path.map_trans,Path.cast_trans _ _ rfl hY.symm hX.symm,
      Path.cast_trans _ _ rfl rfl hY.symm,Path.cast_rfl_rfl]
    change (p₀.trans (q₀.cast rfl hY.symm)).trans (u₀.cast hY.symm hX.symm) = _
    rw [hu]
    rfl
  change fundamentalGroupEquiv D C hInv hConv x (FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk ((p₀.trans (projectedLoop D C hInv γ q)).trans p₀.symm))) = _
  rw [←hMap]
  exact fundamentalGroupEquiv_projectedLoop D C hInv hConv γ α

end WP.V5.Stage1.CorePI1
