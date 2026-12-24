import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfaceDiskEuler
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfaceClassification
import Papers.WP.Proof.Topology.Clutching.ComplexRadialHomotopy

/-! A disk and its puncture compute the change of the singular Euler characteristic. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open WP.Topology WP.Topology.StandardOrientable WP.ComplexPhaseHomotopy
open _root_.Topology Set Metric
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Capping

variable {M : Type} [TopologicalSpace M]


theorem disk_patch [ChartedSpace ℂ M] (x : M) :
    ∃ (V : Set M), IsOpen V ∧ ∃ (hx : x ∈ V) (e : V ≃ₜ ℂ), e ⟨x, hx⟩ = 0 := by
  let c := chartAt ℂ x
  have hx : x ∈ c.source := mem_chart_source ℂ x
  obtain ⟨r, hr, ht⟩ := Metric.isOpen_iff.mp c.open_target _ (c.map_source hx)
  let U := ball (c x) r
  let V := c.symm '' U
  have hv : x ∈ V := ⟨c x, mem_ball_self hr, c.left_inv hx⟩
  let u : U ≃ₜ V := c.symm.homeomorphOfImageSubsetSource ht rfl
  let v : (ball (0 : ℂ) 1) ≃ₜ U :=
    (OpenPartialHomeomorph.unitBallBall (c x) r hr).toHomeomorphSourceTarget
  let E : V ≃ₜ ℂ := ((Homeomorph.unitBall.trans v).trans u).symm
  exact ⟨V, c.symm.isOpen_image_of_subset_source isOpen_ball ht, hv,
    E.trans (Homeomorph.subRight (E ⟨x, hv⟩)), sub_self _⟩

def deleted_disk {V : Set M} {x : M} (hx : x ∈ V)
    (e : V ≃ₜ ℂ) (he : e ⟨x, hx⟩ = 0) :
    ↥(({x} : Set M)ᶜ ∩ V) ≃ₜ PuncturedComplex where
  toFun z := ⟨e ⟨z, z.property.2⟩,
    fun h => z.property.1 (congrArg Subtype.val (e.injective (h.trans he.symm)))⟩
  invFun z := ⟨e.symm z, fun h => z.property (by
    have h' : e.symm z = ⟨x, hx⟩ := Subtype.ext h
    rw [← e.apply_symm_apply z.val, h', he]), (e.symm z).property⟩
  left_inv z := Subtype.ext
    (congrArg (fun t : V => t.val) (e.symm_apply_apply ⟨z, z.property.2⟩))
  right_inv z := Subtype.ext (e.apply_symm_apply _)
  continuous_toFun := (e.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _
  continuous_invFun :=
    (continuous_subtype_val.comp (e.symm.continuous.comp continuous_subtype_val)).subtype_mk _

theorem covered_puncture [T2Space M] [ChartedSpace ℂ M] (x : M) :
    Nonempty (DiskCover M ({x} : Set M)ᶜ) := by
  obtain ⟨V, ho, hx, e, he⟩ := disk_patch x
  refine ⟨⟨V, ?_, e.toHomotopyEquiv.trans (Classical.choice
    (ContractibleSpace.hequiv_unit ℂ)), (deleted_disk hx e he).toHomotopyEquiv.trans
      (puncturedCircleHomotopyEquiv.trans
        (AddCircle.homeomorphCircle one_ne_zero).symm.toHomotopyEquiv)⟩⟩
  intro y
  rw [isClosed_singleton.isOpen_compl.interior_eq, ho.interior_eq]
  by_cases h : y = x
  · exact Or.inr (h.symm ▸ hx)
  exact Or.inl h

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Capping
