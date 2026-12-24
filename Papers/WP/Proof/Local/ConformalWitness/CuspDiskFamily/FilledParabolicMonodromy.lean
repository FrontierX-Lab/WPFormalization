import Papers.WP.Proof.Local.ConformalWitness.CuspDiskFamily.FilledFundamentalGroup
import Papers.WP.Proof.Local.ConformalWitness.ParabolicLoops.HorizontalRepresentative
import Papers.WP.Proof.Geometry.ParabolicClosedHeight

/-! Primitive parabolic monodromies and all of their powers die under the
actual cusp-filling inclusion. The contracting chart belongs to the same
literal parabolic cusp class as the constructed horocycle. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.CuspDiskFamily

open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates
open WP.V5.Local.ConformalWitness.ParabolicLoops
open WP.Topology.SubsetPathHomotopy

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private theorem deckClass_parabolic_basepoint_change (δ : Γ) {z w : ℍ}
    (a : Path z w) (p : Path w (δ • w))
    (h : FundamentalGroup.map (oldInclusion Γ) (OrbitSurface.projection Γ w)
      (Loops.projectedLoopClass Γ δ p) = 1) :
    FundamentalGroup.map (oldInclusion Γ) (OrbitSurface.projection Γ z)
      ((Loops.fundamentalGroupEquiv Γ z).symm (MulOpposite.op δ)) = 1 := by
  let π := OrbitSurface.projection Γ
  let hπ := OrbitSurface.continuous_projection Γ
  let hd : Continuous (fun v : ℍ => δ • v) := (isometry_smul ℍ (δ : SL(2, ℝ))).continuous
  let δa : Path (δ • w) (δ • z) := a.symm.map hd
  let P := (a.trans p).trans δa
  have he : (Loops.fundamentalGroupEquiv Γ z).symm (MulOpposite.op δ) =
      Loops.projectedLoopClass Γ δ P := by
    apply (Loops.fundamentalGroupEquiv Γ z).injective
    rw [MulEquiv.apply_symm_apply, Loops.fundamentalGroupEquiv_projectedLoop]
  let f := oldInclusion Γ
  let u := (a.map hπ).map f.continuous
  let v := (Loops.projectedLoop Γ δ p).map f.continuous
  have hPaths : (Loops.projectedLoop Γ δ P).map f.continuous = (u.trans v).trans u.symm := by
    apply Path.ext
    funext t
    have hv (s : unitInterval) : v s = f (π (p s)) := rfl
    have hu (s : unitInterval) : u s = f (π (a s)) := rfl
    have hδ (s : unitInterval) : f (π (δa s)) = u.symm s := by
      change f (π (δ • a.symm s)) = f (π (a (unitInterval.symm s)))
      exact congrArg f (OrbitSurface.projection_smul Γ δ (a.symm s))
    change f (π (P t)) = ((u.trans v).trans u.symm) t
    dsimp only [P]
    rw [Path.trans_apply, Path.trans_apply]
    split
    · rw [Path.trans_apply, Path.trans_apply]
      split
      · exact (hu _).symm
      · exact (hv _).symm
    · exact hδ _
  rw [he]
  change Path.Homotopic.Quotient.mk ((Loops.projectedLoop Γ δ P).map f.continuous) = _
  have hV : Path.Homotopic.Quotient.mk v = Path.Homotopic.Quotient.refl (f (π w)) := h
  rw [hPaths, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans, hV]
  rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.refl_trans,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_symm]
  rfl

/-- Every nontrivial parabolic deck element maps to the trivial class after
filling its original (unoriented) cusp. No finite generation is needed. -/
theorem parabolic_monodromy_trivial_after_filling (z : ℍ) (γ : Γ) (hne : γ ≠ 1)
    (hpar : |Matrix.trace (γ : SL(2, ℝ)).val| = 2) :
    FundamentalGroup.map (oldInclusion Γ) (OrbitSurface.projection Γ z)
      ((Loops.fundamentalGroupEquiv Γ z).symm (MulOpposite.op γ)) = 1 := by
  let : PathConnectedSpace ℍ := planeCoordinates.symm.pathConnectedSpace
  obtain ⟨P, δ, q, m, hq, _hm, hform, hact, hδpar, hδprim, hγpow, _⟩ :=
    exists_actual_parabolic_cusp_frame Γ γ hne hpar
  have hdne : δ ≠ 1 := by
    intro hd
    exact hne (hγpow.trans (by simp [hd]))
  let c : ParabolicCuspClass Γ :=
    Quotient.mk (parabolicCuspSetoid Γ) ⟨δ, hdne, hδpar, hδprim⟩
  let y := Real.exp (cuspCutHeight q (fillCut / 2))
  have hy : 0 < y := Real.exp_pos _
  have hAct : ∀ v : ℍ, (δ : SL(2, ℝ)) • (P • v) = P • (unipotent q • v) := by
    simpa only [unipotent_smul] using hact
  let F := framedHorizontal P q y hy
  let w := F 0
  let p : Path w (δ • w) := {
    toContinuousMap := F
    source' := rfl
    target' := framedHorizontal_endpoint Γ δ P q y hy hAct }
  let U := range (centerChart Γ c)
  let : ContractibleSpace U := filledCenterChart_contractible Γ c
  let : SimplyConnectedSpace U := SimplyConnectedSpace.ofContractible U
  let f := oldInclusion Γ
  let v := (Loops.projectedLoop Γ δ p).map f.continuous
  have hV : range v ⊆ U := by
    rintro _ ⟨t, rfl⟩
    have hpt : OrbitSurface.projection Γ (F t) ∈
        range (classDiskMap Γ fillCut fillCut_pos c) := by
      rw [range_classDiskMap, show cuspClassRegionAt Γ fillCut c = cuspRegion Γ fillCut δ from rfl]
      refine ⟨F t, ?_, rfl⟩
      apply (displacementRegion_coordinate_height P δ q hform hq fillCut fillCut_pos (F t)).mpr
      change cuspCutHeight q fillCut < Real.log (P⁻¹ • F t).im
      have hCoord : (P⁻¹ • F t).im = y := by
        change (P⁻¹ • (P • ParabolicDeformation.horizontal q y hy (t : ℝ))).im = y
        rw [inv_smul_smul]
        rfl
      rw [hCoord, show Real.log y = cuspCutHeight q (fillCut / 2) from Real.log_exp _]
      exact cuspCutHeight_strictAnti q hq (half_pos fillCut_pos) (half_lt_self fillCut_pos)
    obtain ⟨s, hs⟩ := hpt
    refine ⟨punctureInclusion s, ?_⟩
    rw [centerChart_puncture Γ c s, hs]
    rfl
  have hRefl : range (Path.refl (f (OrbitSurface.projection Γ w))) ⊆ U := by
    rintro _ ⟨t, rfl⟩
    exact hV ⟨0, v.source⟩
  have hnull : FundamentalGroup.map (oldInclusion Γ) (OrbitSurface.projection Γ w)
      (Loops.projectedLoopClass Γ δ p) = 1 :=
    Path.Homotopic.Quotient.eq.mpr (homotopic_of_range_subset v _ hV hRefl)
  have hPrimitive := deckClass_parabolic_basepoint_change Γ δ
    (PathConnectedSpace.somePath z w) p hnull
  have he : ((Loops.fundamentalGroupEquiv Γ z).symm (MulOpposite.op γ)) =
      ((Loops.fundamentalGroupEquiv Γ z).symm (MulOpposite.op δ)) ^ m := by
    rw [hγpow, MulOpposite.op_pow, map_pow]
  rw [he, map_pow, hPrimitive, one_pow]

/-- The normal closure of the original parabolic elements lies in the
kernel of the actual filling map, identified through the original covering. -/
theorem parabolic_normalClosure_le_filling_kernel (z : ℍ) :
    Subgroup.normalClosure {g : Γᵐᵒᵖ | g.unop ≠ 1 ∧
      |Matrix.trace (g.unop : SL(2, ℝ)).val| = 2} ≤
      ((FundamentalGroup.map (oldInclusion Γ) (OrbitSurface.projection Γ z)).comp
        (Loops.fundamentalGroupEquiv Γ z).symm.toMonoidHom).ker := by
  apply Subgroup.normalClosure_le_normal
  rintro g ⟨hne, hpar⟩
  exact MonoidHom.mem_ker.mpr (parabolic_monodromy_trivial_after_filling Γ z g.unop hne hpar)

end WP.V5.Local.ConformalWitness.CuspDiskFamily
