import Papers.WP.Proof.Local.ConformalWitness.CuspDiskFamily.OpenCharts
import Papers.WP.Proof.Geometry.ActualClosedCuspTails

noncomputable section
open Set Complex Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.FilledComplex
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Local.ConformalWitness.CuspDiskFamily

/-- The actual old cusp subtail, with zero still removed. -/
def radialTail (Γ : Subgroup SL(2, ℝ)) (γ : Γ) (P : SL(2, ℝ)) (q : ℝ)
    (hform : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q)
    (hq : q ≠ 0) (e : ℝ) (he : 0 < e) (a : ℝ) : Set (OrbitSurface Γ) :=
  cuspDiskInclusion Γ γ P q hform hq e he ''
    {w : PuncturedDisk (cuspDiskRadius e) | ‖w.val‖ ≤ a}

/-- Continuous genuine disk coordinate on the EXISTING entire closed tail,
including its actual boundary height; not a chosen abstract radial value. -/
def closedTailCoordinate (P A : SL(2, ℝ)) (q : ℝ)
    (hform : inFrame P A = unipotent q ∨ inFrame P A = -unipotent q)
    (hq : q ≠ 0) (e : ℝ) :
    C(AddCircle q × Ici (cuspCutHeight q e), ℂ) where
  toFun p := (parabolicDiskHomeomorph P A q hform hq
    ((parabolicQuotientHomeomorph P A q hform).symm (p.1, p.2.val))).val
  continuous_toFun := continuous_subtype_val.comp
    ((parabolicDiskHomeomorph P A q hform hq).continuous.comp
      ((parabolicQuotientHomeomorph P A q hform).symm.continuous.comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))))

theorem radialTail_eq_closedTail_sublevel (Γ : Subgroup SL(2, ℝ)) (γ : Γ)
    (P : SL(2, ℝ)) (q : ℝ)
    (hform : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q)
    (hq : q ≠ 0) (e : ℝ) (he : 0 < e) (a : ℝ) (ha : a < cuspDiskRadius e) :
    radialTail Γ γ P q hform hq e he a =
      actualClosedTail Γ γ P q hform e ''
        {p | ‖closedTailCoordinate P γ q hform hq e p‖ ≤ a} := by
  let E := parabolicQuotientHomeomorph P γ q hform
  let D := cyclicCuspDiskHomeomorph P γ q hform hq e he
  ext x
  constructor
  · rintro ⟨w, hw, rfl⟩
    let u := (D.symm w).val
    have hu : u ∈ cyclicCusp γ e := (D.symm w).property
    have hy : cuspCutHeight q e < (E u).2 :=
      (cyclicCusp_coordinate_height P γ q hform hq e he u).mp hu
    let p : AddCircle q × Ici (cuspCutHeight q e) := ((E u).1, ⟨(E u).2, hy.le⟩)
    have hW : closedTailCoordinate P γ q hform hq e p = w.val := by
      change (parabolicDiskHomeomorph P γ q hform hq (E.symm (E u))).val = w.val
      rw [E.symm_apply_apply]
      change (D (D.symm w)).val = w.val
      rw [D.apply_symm_apply]
    refine ⟨p, ?_, ?_⟩
    · change ‖closedTailCoordinate P γ q hform hq e p‖ ≤ a
      rw [hW]
      exact hw
    change cuspInclusion Γ γ (E.symm (E u)) = cuspInclusion Γ γ u
    rw [E.symm_apply_apply]
  · rintro ⟨p, hp, rfl⟩
    let u := E.symm (p.1, p.2.val)
    have hu : u ∈ cyclicCusp γ e := by
      apply (cyclicCusp_iff_disk_radius P γ q hform hq e he u).mpr
      exact hp.trans_lt ha
    let w := D ⟨u, hu⟩
    refine ⟨w, hp, ?_⟩
    change cuspInclusion Γ γ ((D.symm (D ⟨u, hu⟩)).val) = cuspInclusion Γ γ u
    rw [D.symm_apply_apply]

/-- The finite-radius part approaching the added center is CLOSED in the
ORIGINAL Q. This supplies actual old/new Hausdorff separation. -/
theorem isClosed_radialTail (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (γ : Γ)
    (hγ : γ ∈ primitiveParabolics Γ) (P : SL(2, ℝ)) (q : ℝ)
    (hform : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q)
    (hq : q ≠ 0) (e : ℝ) (he : 0 < e) (hesmall : e < 1/4)
    (a : ℝ) (ha : a < cuspDiskRadius e) :
    IsClosed (radialTail Γ γ P q hform hq e he a) := by
  rw [radialTail_eq_closedTail_sublevel Γ γ P q hform hq e he a ha]
  exact (actualClosedTail_isClosedEmbedding Γ γ hγ P q hform hq e he hesmall).isClosedMap _
    (isClosed_le (continuous_norm.comp (closedTailCoordinate P γ q hform hq e).continuous)
      continuous_const)

end WP.V5.Local.ConformalWitness.FilledComplex
