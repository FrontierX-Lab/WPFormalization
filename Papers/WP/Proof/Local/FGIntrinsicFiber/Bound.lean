import Papers.WP.Proof.Local.FGIntrinsicFiber.Realization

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

/-- Uniform intrinsic REAL fiber bound on any actual canonical Nielsen core
with finite core area and compact geodesic boundary. The cofinite double and
complete true boundary system are CONSTRUCTED. The whole funnel cover itself
may have infinite area. No new classical input, WP or tuple bound is assumed. -/
theorem uniform_core_real_intrinsic_fiber_bound (R : ℝ) (hR : 0≤R) :
    ∃ M : ℕ, ∀ (Gamma : SurfaceGroup) (l : SL2Lift Gamma.val.group)
      (hgeo : LocallyGeodesicBoundary (CoreCover.coreDomain Gamma.val.group))
      (o : ℍ) (ho : o∈interior (CoreCover.coreDomain Gamma.val.group))
      (_hB : IsCompact (boundary l.group (CoreCover.coreDomain Gamma.val.group)))
      (hf : OrbitSurface.area l.group (imageDomain l.group (CoreCover.coreDomain Gamma.val.group))≠⊤),
    ∃ (k : ℕ) (beta : BoundarySystem Gamma k),
      ∀ (j : ℕ) (f : (Fin j→PSL2)→ℝ), Measurable f →
      ∀ C : ℝ, (∀ a, |f a|≤C) →
      |∫ fr, signedQuotientTupleSum Gamma R j
        (relativeCoreSubset (realizedCore Gamma l hgeo o ho hf) Gamma j)
        (relativeCoreSubset_invariant (realizedCore Gamma l hgeo o ho hf)
          (realizedCore_regularity Gamma l hgeo o ho hf)
          (realizedCore_domain_source Gamma l hgeo o ho hf) Gamma
          (realizedCore_sourceDeck Gamma l hgeo o ho hf) j) f fr ∂frameMeasure Gamma|≤
        (M : ℝ)^j*C*(((realizedCore Gamma l hgeo o ho hf).area univ).toReal+
          (∑ i : Fin k, beta.lengths i)*Real.sinh (R/2)) := by
  obtain ⟨M,hM⟩ := IntrinsicFiber.uniform_native_real_intrinsic_fiber_bound R hR
  refine ⟨M,?_⟩
  intro Gamma l hgeo o ho hB hf
  let : IsCancelSMul Gamma.val.group ℍ :=
    UniformPrimitiveProof.free_psl_of_discrete_torsionFree Gamma.val.group Gamma.property.2
  let : DiscreteTopology l.group := CoherentLift.lift_discrete Gamma.val.group l
  let : IsCancelSMul l.group ℍ := CoherentLift.lift_free Gamma.val.group l
  let K := CoreCover.coreDomain Gamma.val.group
  let hi := FGCore.core_invariant Gamma.val.group l
  let hc := CoreCover.coreDomain_closed Gamma.val.group
  let hv := CoreCover.coreDomain_convex Gamma.val.group
  let Delta := wallEvenSL l.group K o ho
  let F := CoreDoubleSeam.seamClasses l.group K hi hc hv hgeo o ho hB
  let := wallEvenSL_discrete l.group K hi hc hv hgeo o ho
  let := wallEvenSL_free l.group K hi hc hv hgeo o ho
  have hs := CoreDoubleSeam.seamClasses_simple l.group K hi hc hv hgeo o ho hB
  have hd := CoreDoubleSeam.seamClasses_disjoint l.group K hi hc hv hgeo o ho hB
  have hz := CoreDoubleSeam.interior_subset_cutOpen l.group K hi hc hv hgeo o ho hB ho
  have hfin := CoreCatalogue.even_finite_area l.group K hi hc hv hgeo o ho hf
  have hg := CoreDoubleSeam.pieceGroup_eq l.group K hi hc hv hgeo o ho hB
  have hdom := CoreDoubleSeam.pieceDomain_eq l.group K hi hc hv hgeo o ho hB
  obtain ⟨k,⟨beta⟩,_⟩ := CoreSL.exists_boundarySystem_of_cut Gamma l Delta F hs hd o hz hg hdom
  refine ⟨k,beta,?_⟩
  have hEq : FiniteCut.finiteCutQuotientSurface Delta hfin F hs hd o hz=
      realizedCore Gamma l hgeo o ho hf := realizedCore_cutSurface Gamma l hgeo o ho hB hf
  have hAll := hM Delta hfin F hs hd o hz
  dsimp only at hAll
  rw [hEq] at hAll
  exact hAll (realizedCore_regularity Gamma l hgeo o ho hf)
    (realizedCore_domain_source Gamma l hgeo o ho hf) Gamma
    (realizedCore_sourceDeck Gamma l hgeo o ho hf) k beta

end WP.V5.Local.FGIntrinsicFiber
