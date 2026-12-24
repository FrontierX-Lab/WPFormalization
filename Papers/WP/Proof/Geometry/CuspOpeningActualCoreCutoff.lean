import Papers.WP.Proof.Geometry.CuspOpeningCutoffConjugacy
import Papers.WP.Proof.Geometry.CoherentSL.Lift
import Papers.WP.Proof.Spectral.CriticalMatching.ModelCoreBudget.CompleteCoreImage
import Papers.WP.Proof.Spectral.Funnel.NativeCorePI1.LiftCoreTopology

/-! The P.3 cutoff condition lives on the actual projected Nielsen core.
Coherent spin choices and coordinate representatives preserve it exactly. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.CuspOpening
open WP.Geometry.HyperbolicModel
open WP.V5.Local WP.V5.Local.Representation WP.V5.Task2.CriticalMoving.Joint
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.ReferenceCutModel WP.V5.Stage1.ModelCoreBudget
open WP.V5.Spectral.NativeCorePI1Proof WP.V5.Spectral.QuotientConjugacyProof
open WP.V5.Spectral.ConjugateExponentProof

local instance openingDeckFree (Gamma : SurfaceGroup) : IsCancelSMul Gamma.val.group ℍ :=
  native_free_of_torsionFree Gamma.val.group Gamma.property.2

local instance openingLiftDiscrete (Gamma : SurfaceGroup) (l : SL2Lift (Deck Gamma)) :
    DiscreteTopology l.group := lift_discrete Gamma.val.group l

local instance openingLiftFree (Gamma : SurfaceGroup) (l : SL2Lift (Deck Gamma)) :
    IsCancelSMul l.group ℍ := lift_free Gamma.val.group l

/-- The physical property uses the complete quotient and its actual projected
closed core. The cutoffs with a different coherent lift are equivalent below. -/
def HasActualCoreOpeningCutoff (Gamma : SurfaceGroup) (a E : ℝ≥0∞) : Prop :=
  ∀ l : SL2Lift (Deck Gamma), HasOpeningCutoff l.group
    (OrbitSurface.projection l.group '' CoreCover.coreDomain Gamma.val.group) a E

theorem actual_core_opening_cutoff_lift_iff (Gamma Lambda : SurfaceGroup)
    (lGamma : SL2Lift (Deck Gamma)) (lLambda : SL2Lift (Deck Lambda)) (C : PSL2)
    (hC : Gamma.val.group.map (MulAut.conj C).toMonoidHom = Lambda.val.group)
    (a E : ℝ≥0∞) :
    HasOpeningCutoff lLambda.group
      (OrbitSurface.projection lLambda.group '' CoreCover.coreDomain Lambda.val.group) a E ↔
    HasOpeningCutoff lGamma.group
      (OrbitSurface.projection lGamma.group '' CoreCover.coreDomain Gamma.val.group) a E := by
  let e := completeLiftedConjugacy Gamma Lambda lGamma lLambda C hC
  let K := OrbitSurface.projection lGamma.group '' CoreCover.coreDomain Gamma.val.group
  obtain ⟨A,hA⟩ := QuotientGroup.mk_surjective C
  have he (z : ℍ) : e (OrbitSurface.projection lGamma.group z) =
      OrbitSurface.projection lLambda.group (A • z) := by
    rw [completeLiftedConjugacy_projection]
    rw [←hA]
    rfl
  have hK : MeasurableSet K :=
    (ConvexDomain.imageDomain_closed lGamma.group _ (lift_core_invariant Gamma lGamma)
      (CoreCover.coreDomain_closed Gamma.val.group)).measurableSet
  rw [← completeLiftedConjugacy_core_image Gamma Lambda lGamma lLambda C hC]
  exact has_opening_cutoff_conjugate_iff lGamma.group lLambda.group e A he
    (completeLiftedConjugacy_measurePreserving Gamma Lambda lGamma lLambda C hC) K hK a E

/-- A single actual quotient realization is enough to certify the intrinsic
condition used in the physical count. -/
theorem has_actual_core_opening_cutoff_of_lift (Gamma : SurfaceGroup)
    (l : SL2Lift (Deck Gamma)) (a E : ℝ≥0∞)
    (h : HasOpeningCutoff l.group
      (OrbitSurface.projection l.group '' CoreCover.coreDomain Gamma.val.group) a E) :
    HasActualCoreOpeningCutoff Gamma a E := by
  intro l'
  exact (actual_core_opening_cutoff_lift_iff Gamma Gamma l l' 1 (by
    ext b
    simp [Subgroup.mem_map]) a E).mpr h

/-- Any of the actual PSL group conjugacies gives the same P.3 condition,
using native support area, weak energy, and the entire real frontier. -/
theorem has_actual_core_opening_cutoff_conjugacy_iff (Gamma Lambda : SurfaceGroup) (C : PSL2)
    (hC : Gamma.val.group.map (MulAut.conj C).toMonoidHom = Lambda.val.group) (a E : ℝ≥0∞) :
    HasActualCoreOpeningCutoff Gamma a E ↔ HasActualCoreOpeningCutoff Lambda a E := by
  constructor
  · intro h lLambda
    obtain ⟨lGamma⟩ := nonempty_conjugate_lift Lambda.val.group Gamma.val.group C⁻¹
      (conjugate_map_inverse Gamma Lambda C hC) lLambda
    exact (actual_core_opening_cutoff_lift_iff Gamma Lambda lGamma lLambda C hC a E).mpr (h lGamma)
  · intro h lGamma
    obtain ⟨lLambda⟩ := nonempty_conjugate_lift Gamma.val.group Lambda.val.group C hC lGamma
    exact (actual_core_opening_cutoff_lift_iff Gamma Lambda lGamma lLambda C hC a E).mp (h lLambda)

end WP.V5.CuspOpening
