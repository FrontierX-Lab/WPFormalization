import Papers.WP.Proof.Local.FrameConjugacy.Deck

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory Topology
namespace WP.V5.Local.FrameConjugacy
open WP.V5.Local WP.V5.Local.Representation
variable (Gamma Delta : SurfaceGroup) (q : PSL2)
  (hgroup : Gamma.val.group.map (MulAut.conj q).toMonoidHom = Delta.val.group)

/-- Actual Γ\PSL → Δ\PSL map, [x] ↦ [q*x], with Δ=qΓq^-1. -/
def frameMap : FrameBundle Gamma → FrameBundle Delta :=
  Quotient.map (fun x : PSL2 => q*x) (by
    intro g h hgh
    obtain ⟨a,ha⟩ := MulAction.mem_orbit_iff.mp hgh
    apply MulAction.mem_orbit_iff.mpr
    refine ⟨deckEquiv Gamma Delta q hgroup a, ?_⟩
    change (deckEquiv Gamma Delta q hgroup a : PSL2)*(q*h)=q*g
    rw [deckEquiv_val,←ha]
    change (q*(a : PSL2)*q⁻¹)*(q*h)=q*((a : PSL2)*h)
    group)

@[simp] theorem frameMap_projection (x : PSL2) :
    frameMap Gamma Delta q hgroup (frameProjection Gamma x)=frameProjection Delta (q*x) := rfl

@[fun_prop] theorem continuous_frameMap : Continuous (frameMap Gamma Delta q hgroup) := by
  have hq : IsOpenQuotientMap (frameProjection Gamma) := MulAction.isOpenQuotientMap_quotientMk
  apply hq.continuous_comp_iff.mp
  change Continuous (fun x : PSL2 => frameProjection Delta (q*x))
  exact (continuous_frameProjection Delta).comp (continuous_const.mul continuous_id)

@[fun_prop] theorem measurable_frameMap : Measurable (frameMap Gamma Delta q hgroup) :=
  (continuous_frameMap Gamma Delta q hgroup).measurable

end WP.V5.Local.FrameConjugacy
