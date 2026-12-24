import Papers.WP.Proof.Local.FGIntrinsicFiber.Bound

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Local.FGIntrinsicFiber
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.NativeCoreDeck WP.V5.Local.CoreMarking WP.V5.Local.CarrierIntegrability
open WP.V5.Local.SupportConjugation WP.V5.Stage1 WP.External.HyperbolicPacking
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain

local instance (Gamma : SurfaceGroup) : IsCancelSMul Gamma.val.group ℍ :=
  UniformPrimitiveProof.free_psl_of_discrete_torsionFree Gamma.val.group Gamma.property.2
local instance (Gamma : SurfaceGroup) (l : SL2Lift Gamma.val.group) : DiscreteTopology l.group :=
  CoherentLift.lift_discrete Gamma.val.group l
local instance (Gamma : SurfaceGroup) (l : SL2Lift Gamma.val.group) : IsCancelSMul l.group ℍ :=
  CoherentLift.lift_free Gamma.val.group l

variable (Gamma : SurfaceGroup) (l : SL2Lift Gamma.val.group)
  (hfg : Gamma.val.group.FG) (hnc : ¬IsCyclic Gamma.val.group)

lemma finitely_generated_core_sourceDeck :
    sourceDeck (FGCore.coreSurface Gamma.val.group l hfg hnc)=Gamma.val.group :=
  sourceDeck_eq_of_lift _ Gamma.val.group l rfl

lemma finitely_generated_core_domain_source :
    (FGCore.coreSurface Gamma.val.group l hfg hnc).domain=
      CoreCover.coreDomain (sourceDeck (FGCore.coreSurface Gamma.val.group l hfg hnc)) := by
  rw [finitely_generated_core_sourceDeck Gamma l hfg hnc]
  rfl

lemma finitely_generated_core_regularity :
    DeckRegularity (FGCore.coreSurface Gamma.val.group l hfg hnc) := by
  constructor
  · rw [finitely_generated_core_sourceDeck Gamma l hfg hnc];exact Gamma.property.1
  · rw [finitely_generated_core_sourceDeck Gamma l hfg hnc];exact Gamma.property.2

/-- Same full canonical core record; only ordinary geometric proof arguments
are changed from the old weaker conjunction to its approved stronger supplier. -/
lemma finitely_generated_core_eq_realizedCore :
    let hK:=StrongFGCore.Classical.finitelyGenerated_core_geometry Gamma.val.group l hfg hnc
    FGCore.coreSurface Gamma.val.group l hfg hnc=
      realizedCore Gamma l hK.2.1 hK.1.choose hK.1.choose_spec hK.2.2.1 := rfl

/-- The actual intrinsic fiber bound on the SAME finite-generated PSL
holonomy core. Normal core geometry and its true boundary system are derived;
no root confinement, expectation, count, class or MI hypothesis is introduced.
Only the previously approved ordinary FG-core and native tube inputs remain. -/
theorem uniform_finitely_generated_real_intrinsic_fiber_bound (R : ℝ) (hR : 0≤R) :
    ∃ M : ℕ, ∀ (Gamma : SurfaceGroup) (l : SL2Lift Gamma.val.group)
      (hfg : Gamma.val.group.FG) (hnc : ¬IsCyclic Gamma.val.group),
    ∃ (k : ℕ) (beta : BoundarySystem Gamma k),
      ∀ (j : ℕ) (f : (Fin j→PSL2)→ℝ), Measurable f →
      ∀ C : ℝ, (∀ a, |f a|≤C) →
      |∫ fr, signedQuotientTupleSum Gamma R j
        (relativeCoreSubset (FGCore.coreSurface Gamma.val.group l hfg hnc) Gamma j)
        (relativeCoreSubset_invariant (FGCore.coreSurface Gamma.val.group l hfg hnc)
          (finitely_generated_core_regularity Gamma l hfg hnc)
          (finitely_generated_core_domain_source Gamma l hfg hnc) Gamma
          (finitely_generated_core_sourceDeck Gamma l hfg hnc) j) f fr ∂frameMeasure Gamma|≤
        (M : ℝ)^j*C*(((FGCore.coreSurface Gamma.val.group l hfg hnc).area univ).toReal+
          (∑ i : Fin k, beta.lengths i)*Real.sinh (R/2)) := by
  obtain ⟨M,hM⟩ := uniform_core_real_intrinsic_fiber_bound R hR
  refine ⟨M,?_⟩
  intro Gamma l hfg hnc
  have hK:=StrongFGCore.Classical.finitelyGenerated_core_geometry Gamma.val.group l hfg hnc
  have hBound := hM Gamma l hK.2.1 hK.1.choose hK.1.choose_spec
    (CompactCoreBoundary.core_boundary_compact Gamma.val.group l hfg hnc) hK.2.2.1
  exact hBound

end WP.V5.Local.FGIntrinsicFiber
