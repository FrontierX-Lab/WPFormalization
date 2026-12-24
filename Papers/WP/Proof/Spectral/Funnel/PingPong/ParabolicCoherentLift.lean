import Papers.WP.Proof.Spectral.Funnel.PingPong.DiscreteParabolicGroup

/-! A constructed coherent effective SL lift of the literal source group.
The full SL preimage containing −1 is never substituted for this free lift. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.FunnelPingPongProof
open Set WP.V5.Local WP.V5.Local.Representation
open scoped UpperHalfPlane MatrixGroups

def parabolicLiftEquivalence (w : ℝ) (hw : 2 < w) :
    (sourceHom w).range ≃* (sourcePSLHom w).range :=
  (MonoidHom.ofInjective (sourceHom_injective w hw)).symm.trans
    (MonoidHom.ofInjective (sourcePSLHom_injective w hw))

lemma parabolicLiftEquivalence_projects (w : ℝ) (hw : 2 < w) (a : (sourceHom w).range) :
    (QuotientGroup.mk (a:SL(2,ℝ)):PSL2)=(parabolicLiftEquivalence w hw a:PSL2) := by
  change (QuotientGroup.mk (a:SL(2,ℝ)):PSL2)=
    sourcePSLHom w ((MonoidHom.ofInjective (sourceHom_injective w hw)).symm a)
  change (QuotientGroup.mk (a:SL(2,ℝ)):PSL2)=
    (QuotientGroup.mk
      (sourceHom w ((MonoidHom.ofInjective (sourceHom_injective w hw)).symm a)):PSL2)
  rw [MonoidHom.apply_ofInjective_symm]

/-- The genuine source SL subgroup is discrete too. -/
theorem sourceSLGroup_discrete (w : ℝ) (hw : 2 < w) :
    DiscreteTopology (sourceHom w).range := by
  let _ := sourcePSLGroup_discrete w hw
  have he : Continuous (parabolicLiftEquivalence w hw) := by
    apply continuous_induced_rng.mpr
    change Continuous (fun a:(sourceHom w).range=>
      (parabolicLiftEquivalence w hw a:PSL2))
    have hfun : (fun a:(sourceHom w).range=>(parabolicLiftEquivalence w hw a:PSL2))=
        (fun a:(sourceHom w).range=>(QuotientGroup.mk (a:SL(2,ℝ)):PSL2)) :=
      funext (fun a=>(parabolicLiftEquivalence_projects w hw a).symm)
    rw [hfun]
    exact QuotientGroup.continuous_mk.comp continuous_subtype_val
  apply discreteTopology_of_isOpen_singleton_one
  have ho : IsOpen ({1} : Set (sourcePSLHom w).range) := isOpen_discrete _
  convert ho.preimage he using 1
  ext a
  simp only [Set.mem_preimage,Set.mem_singleton_iff,map_eq_one_iff _
    (parabolicLiftEquivalence w hw).injective]

/-- The precise lift used by the existing same-quotient spectral adapter. -/
def parabolicCoherentLift (w : ℝ) (hw : 2 < w) :
    SL2Lift (parabolicSurfaceGroup w hw).val.group where
  group := (sourceHom w).range
  equivalence := parabolicLiftEquivalence w hw
  projects := parabolicLiftEquivalence_projects w hw

theorem sourceSLGroup_torsionFree (w : ℝ) (hw : 2 < w) :
    ∀ (a : (sourceHom w).range) (m : ℕ), 0 < m → a^m=1 → a=1 := by
  intro a m hm ha
  obtain ⟨x,hx⟩:=a.property
  have hp : sourceHom w (x^m)=1 := by
    rw [map_pow,hx]
    exact congrArg Subtype.val ha
  have hxp : x^m=1 := sourceHom_injective w hw (hp.trans (map_one _).symm)
  have hx1 : x=1 := (pow_eq_one_iff_left (Nat.ne_of_gt hm)).mp hxp
  apply Subtype.ext
  change (a:SL(2,ℝ))=1
  simpa only [hx1,map_one] using hx.symm

end WP.V5.Spectral.FunnelPingPongProof
