import Papers.WP.Proof.RandomGeometry.V5BCNative.InfiniteGraftBorel.Table
import Papers.WP.Proof.RandomGeometry.V5BCNative.GeneratorBorel.Surface

/-! Actual infinite group/root measurability for ANY genuine given normal
realization family. No measurability of the realization is a premise or field. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Brownian.BC.InfiniteGraftBorel
open MeasureTheory Set Common VertexRoot CanonicalGraftAtlas GraftRealizationProposal
open WP.V5.Local WP.V5.Local.Representation WP.V5.Brownian.BC.Geometry

theorem actual_holonomy_eq_table (d : InfiniteStarSeed)
    (R : GraftDevelopingRealization (infiniteGraftedData d)) :
    graftHolonomyGroup R.atlas=Subgroup.closure (Set.range (rawGeneratorTable d)) :=
  (actual_holonomy_eq_canonical R).trans (raw_holonomy_eq_table d)

theorem measurable_actualGroup_family {A : Type*} [MeasurableSpace A]
    (d : A → InfiniteStarSeed) (hd : Measurable d)
    (R : ∀a,GraftDevelopingRealization (infiniteGraftedData (d a))) :
    Measurable (fun a => actualGraftGroup (R a).atlas (R a).holonomy) := by
  have hclosed (a : A) : IsClosed (Subgroup.closure (Set.range (rawGeneratorTable (d a))) : Set PSL2) := by
    rw [←actual_holonomy_eq_table (d a) (R a)]
    exact (R a).holonomy.closed
  have hstate := GeneratorBorel.measurable_tableState_family (fun a => rawGeneratorTable (d a))
    (fun n => (measurable_rawGeneratorTable n).comp hd) hclosed
  have he : (fun a => (actualGraftGroup (R a).atlas (R a).holonomy).val)=
      (fun a => GeneratorBorel.tableState ⟨rawGeneratorTable (d a),hclosed a⟩) := by
    funext a
    change SubgroupState.mk _ = SubgroupState.mk _
    apply congrArg SubgroupState.mk
    apply SetLike.coe_injective
    exact congrArg (fun G : Subgroup PSL2 => (G : Set PSL2)) (actual_holonomy_eq_table (d a) (R a))
  exact (he.symm ▸ hstate).subtype_mk

def seedPoint (d : InfiniteStarSeed) : ℍ := d.2.1.2.2.2.val

@[fun_prop] theorem measurable_seedPoint : Measurable seedPoint := by
  apply WP.V5.BC.measurable_sigma_sections
  intro p
  exact (measurable_markPoint p).comp measurable_fst.snd

theorem measurable_actualRootedSurface_family {A : Type*} [MeasurableSpace A]
    (d : A → InfiniteStarSeed) (hd : Measurable d)
    (R : ∀a,GraftDevelopingRealization (infiniteGraftedData (d a))) :
    Measurable (fun a => WP.V5.Local.TupleIntegral.reframedSurface
      (actualGraftGroup (R a).atlas (R a).holonomy) (graftRootFrame (infiniteGraftedData (d a)))) :=
  WP.V5.Local.SurfaceRooting.measurable_reframedSurface.comp
    ((measurable_actualGroup_family d hd R).prodMk
      (continuous_modelFrame.measurable.comp ((measurable_seedPoint.comp hd).prodMk measurable_const)))

theorem measurable_actualRootedState_family {A : Type*} [MeasurableSpace A]
    (d : A → InfiniteStarSeed) (hd : Measurable d)
    (R : ∀a,GraftDevelopingRealization (infiniteGraftedData (d a))) :
    Measurable (fun a => graftRootedHolonomyState (R a)) :=
  measurable_subtype_coe.comp (measurable_actualRootedSurface_family d hd R)

end WP.V5.Brownian.BC.InfiniteGraftBorel
