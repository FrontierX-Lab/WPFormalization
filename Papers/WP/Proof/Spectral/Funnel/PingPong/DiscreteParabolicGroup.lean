import Papers.WP.Proof.Spectral.Funnel.PingPong.EffectiveParabolicRepresentation
import Papers.WP.Proof.Local.Representation.Chabauty
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.Topology.Algebra.OpenSubgroup

/-! Genuine discreteness/torsion-freeness of the SAME effective matrix group.
These are derived, not fields of a proposed funnel/source realization. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.FunnelPingPongProof
open Set WP.V5.Local WP.V5.Local.Representation
open scoped UpperHalfPlane MatrixGroups

theorem sourcePSLGroup_discrete (w : ℝ) (hw : 2 < w) :
    DiscreteTopology (sourcePSLHom w).range := by
  let f : (sourcePSLHom w).range→ℝ := fun a=>‖(((a:PSL2) • UpperHalfPlane.I:ℍ):ℂ)‖
  have hf : Continuous f := by fun_prop
  have h1 : 1 < w-1 := by linarith
  have hi : (w-1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
  have he : {a : (sourcePSLHom w).range | (w-1)⁻¹ < f a ∧ f a < w-1}={1} := by
    ext a
    constructor
    · intro ha
      obtain ⟨x,hx⟩:=a.property
      by_cases hx1 : x=1
      · apply Subtype.ext
        simp only [hx1,map_one] at hx
        exact hx.symm
      · have h:=sourcePSLHom_norm_gap w hw x hx1
        change (w-1)⁻¹ < ‖(((a:PSL2) • UpperHalfPlane.I:ℍ):ℂ)‖ ∧
          ‖(((a:PSL2) • UpperHalfPlane.I:ℍ):ℂ)‖ < w-1 at ha
        rw [hx] at h
        rcases h with h|h
        · exact False.elim (ha.2.not_ge h)
        · exact False.elim (ha.1.not_ge h)
    · intro ha
      have ha1 : a=1 := ha
      rw [ha1]
      change (w-1)⁻¹ < ‖(((1:PSL2) • UpperHalfPlane.I:ℍ):ℂ)‖ ∧
        ‖(((1:PSL2) • UpperHalfPlane.I:ℍ):ℂ)‖ < w-1
      simp only [one_smul,UpperHalfPlane.coe_I,Complex.norm_I]
      exact ⟨hi,h1⟩
  apply discreteTopology_of_isOpen_singleton_one
  rw [←he]
  exact (isOpen_lt continuous_const hf).inter (isOpen_lt hf continuous_const)

/-- Torsion-freeness follows from the proved effective free representation,
using Mathlib's genuine free-group torsion theorem. -/
theorem sourcePSLGroup_torsionFree (w : ℝ) (hw : 2 < w) :
    WP.V5.Local.TorsionFree (sourcePSLHom w).range := by
  intro a m hm ha
  obtain ⟨x,hx⟩:=a.property
  have hp : sourcePSLHom w (x^m)=1 := by
    rw [map_pow,hx]
    exact congrArg Subtype.val ha
  have hxp : x^m=1 := sourcePSLHom_injective w hw (hp.trans (map_one _).symm)
  have hx1 : x=1 := (pow_eq_one_iff_left (Nat.ne_of_gt hm)).mp hxp
  apply Subtype.ext
  change (a:PSL2)=1
  simpa only [hx1,map_one] using hx.symm

/-- The literal A/B effective group as an actual closed discrete torsion-free
surface-group state. Finite core/topology/area and end labels are NOT asserted. -/
def parabolicSurfaceGroup (w : ℝ) (hw : 2 < w) : SurfaceGroup := by
  let _ := sourcePSLGroup_discrete w hw
  let C : ClosedSubgroup PSL2 :=
    { toSubgroup := (sourcePSLHom w).range
      isClosed' := Subgroup.isClosed_of_discreteTopology }
  exact ⟨⟨C⟩,sourcePSLGroup_discrete w hw,sourcePSLGroup_torsionFree w hw⟩

lemma parabolicSurfaceGroup_group (w : ℝ) (hw : 2 < w) :
    (parabolicSurfaceGroup w hw).val.group=(sourcePSLHom w).range := rfl

end WP.V5.Spectral.FunnelPingPongProof
