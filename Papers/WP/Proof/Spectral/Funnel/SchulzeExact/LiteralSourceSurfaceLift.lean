import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.MarkedPrimitiveStability
import Papers.WP.Proof.Geometry.HyperbolicDirichletGeometry
import Papers.WP.Proof.Spectral.Funnel.PingPong.ParabolicCoherentLift

/-! The actual marked SL action already used in the normalized family
is an exact coherent lift of its effective quotient at every waist,
including the literal zero-waist group. -/

noncomputable section
set_option autoImplicit false

open Set Metric
open scoped NNReal MatrixGroups UpperHalfPlane
open WP.V5.Local WP.V5.Local.Representation WP.V5.Task2.CriticalMoving
open WP.V5.Spectral.FunnelPingPongProof WP.V5.Spectral.FunnelWaistBorel
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicDirichlet

namespace WP.V5.Spectral.SchulzeExact

private theorem literal_effective_word_injective (s : ℝ≥0) :
    Function.Injective (sourcePSLHom (sourceParameter s)) := by
  let : IsCancelSMul (sourceGroup s) ℍ := literalNormalSourceFamily.free s
  intro u v huv
  have hAction := congrArg (fun g : PSL2 => g • UpperHalfPlane.I) huv
  rw [sourcePSLHom_smul,sourcePSLHom_smul] at hAction
  have hNative : originalWordEquiv s u • UpperHalfPlane.I =
      originalWordEquiv s v • UpperHalfPlane.I := hAction
  exact (originalWordEquiv s).injective (IsCancelSMul.right_cancel _ _ _ hNative)

private def literalEffectiveWordEquiv (s : ℝ≥0) :
    FreeGroup Bool ≃* (sourcePSLHom (sourceParameter s)).range :=
  MonoidHom.ofInjective (literal_effective_word_injective s)

private theorem literal_effective_group_discrete (s : ℝ≥0) :
    DiscreteTopology (sourcePSLHom (sourceParameter s)).range := by
  let H := (sourcePSLHom (sourceParameter s)).range
  let Γ := sourceGroup s
  let : DiscreteTopology Γ := literalNormalSourceFamily.discrete s
  let : IsCancelSMul Γ ℍ := literalNormalSourceFamily.free s
  let o := UpperHalfPlane.I
  let δ := displacementGap Γ o
  have hδ : 0 < δ := displacementGap_pos Γ o
  let d (g : H) := dist o ((g : PSL2) • o)
  have hC : Continuous d :=
    continuous_const.dist (continuous_subtype_val.smul continuous_const)
  have hSet : {g : H | d g < δ} = {1} := by
    ext g
    change (d g < δ) ↔ g = 1
    constructor
    · intro hg
      obtain ⟨j,hj⟩ := g.property
      let x := originalWordEquiv s j
      have he : d g = dist o (x • o) := by
        unfold d
        rw [← hj,sourcePSLHom_smul]
        rfl
      have hOne : x = 1 := by
        by_contra hn
        exact (not_lt_of_ge (displacementGap_le_mover Γ o x hn)) (he ▸ hg)
      have hJ : j = 1 := (originalWordEquiv s).injective
        (hOne.trans ((originalWordEquiv s).map_one).symm)
      apply Subtype.ext
      change (g : PSL2) = 1
      simpa only [hJ,map_one] using hj.symm
    · rintro rfl
      simpa only [d,Subgroup.coe_one,one_smul,dist_self] using hδ
  apply discreteTopology_of_isOpen_singleton_one
  rw [← hSet]
  exact isOpen_lt hC continuous_const

private theorem literal_effective_group_torsionFree (s : ℝ≥0) :
    TorsionFree (sourcePSLHom (sourceParameter s)).range := by
  intro g n hn hg
  let e := (literalEffectiveWordEquiv s).symm
  have he : (e g) ^ n = 1 := by rw [← map_pow,hg,map_one]
  exact e.injective (((pow_eq_one_iff_left hn.ne').mp he).trans (e.map_one).symm)

/-- The original effective deck group of the normalized source, also
at its zero-waist endpoint. -/
def literalSourceSurfaceGroup (s : ℝ≥0) : SurfaceGroup := by
  let H := (sourcePSLHom (sourceParameter s)).range
  let : DiscreteTopology H := literal_effective_group_discrete s
  let G : ClosedSubgroup PSL2 :=
    { toSubgroup := H
      isClosed' := Subgroup.isClosed_of_discreteTopology }
  exact ⟨⟨G⟩,literal_effective_group_discrete s,literal_effective_group_torsionFree s⟩

/-- The original free normalized SL group is exactly the coherent lift
of the same effective surface family. -/
def literalSourceSurfaceSL2Lift (s : ℝ≥0) : SL2Lift (Deck (literalSourceSurfaceGroup s)) where
  group := sourceGroup s
  equivalence := (originalWordEquiv s).symm.trans (literalEffectiveWordEquiv s)
  projects g := by
    obtain ⟨j,rfl⟩ := (originalWordEquiv s).surjective g
    change (QuotientGroup.mk ((originalWordEquiv s j) : SL(2, ℝ)) : PSL2) =
      sourcePSLHom (sourceParameter s) ((originalWordEquiv s).symm (originalWordEquiv s j))
    rw [(originalWordEquiv s).symm_apply_apply]
    rfl

theorem literal_source_surface_lift_group (s : ℝ≥0) :
    (literalSourceSurfaceSL2Lift s).group = sourceGroup s := rfl

end WP.V5.Spectral.SchulzeExact
