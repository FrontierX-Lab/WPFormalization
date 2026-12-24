import Papers.WP.Proof.Local.ActualSignedFibre.CalibratedFamily
import Papers.WP.Proof.Local.IntrinsicFiber.Nonnegative

/-! Actual nonnegative native bound on the canonical FG core, retaining any
complete boundary catalogue. The even double and finite seam are genuinely
constructed, not a realization or desired bound input. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.SignedWP
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreMarking
open WP.V5.Local.FGIntrinsicFiber WP.V5.Local.IntrinsicFiber WP.V5.Local.FixedTuple
open WP.V5.Local.SupportConjugation WP.V5.Stage1 WP.External.HyperbolicPacking
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain

local instance (Gamma : SurfaceGroup) : IsCancelSMul Gamma.val.group ℍ :=
  UniformPrimitiveProof.free_psl_of_discrete_torsionFree Gamma.val.group Gamma.property.2
local instance (Gamma : SurfaceGroup) (l : SL2Lift Gamma.val.group) : DiscreteTopology l.group :=
  CoherentLift.lift_discrete Gamma.val.group l
local instance (Gamma : SurfaceGroup) (l : SL2Lift Gamma.val.group) : IsCancelSMul l.group ℍ :=
  CoherentLift.lift_free Gamma.val.group l

/-- The nonnegative counterpart on the SAME actual canonical core. One M_R
precedes every group/lift/normal FG data/catalogue/order/test. -/
theorem uniform_fg_nonnegative_bound (R : ℝ) (hR : 0≤R) :
    ∃ M : ℕ, ∀ (Gamma : SurfaceGroup) (l : SL2Lift Gamma.val.group)
      (hfg : Gamma.val.group.FG) (hnc : ¬IsCyclic Gamma.val.group)
      (m : ℕ) (beta : BoundarySystem Gamma m) (j : ℕ)
      (f : (Fin j→PSL2)→ℝ≥0∞) (K : ℝ≥0∞), (∀ a, f a≤K) →
      (∫⁻ fr, quotientTupleSum Gamma R j
        (relativeCoreSubset (FGCore.coreSurface Gamma.val.group l hfg hnc) Gamma j)
        (relativeCoreSubset_invariant (FGCore.coreSurface Gamma.val.group l hfg hnc)
          (finitely_generated_core_regularity Gamma l hfg hnc)
          (finitely_generated_core_domain_source Gamma l hfg hnc) Gamma
          (finitely_generated_core_sourceDeck Gamma l hfg hnc) j) f fr ∂frameMeasure Gamma)≤
      (M : ℝ≥0∞)^j*K*((FGCore.coreSurface Gamma.val.group l hfg hnc).area univ+
        ENNReal.ofReal ((∑ i : Fin m, beta.lengths i)*Real.sinh (R/2))) := by
  obtain ⟨M,hM⟩ := uniform_native_intrinsic_fiber_bound R hR
  refine ⟨M,?_⟩
  intro Gamma l hfg hnc m beta j f K hfK
  let hK:=StrongFGCore.Classical.finitelyGenerated_core_geometry Gamma.val.group l hfg hnc
  let hgeo:=hK.2.1
  let o:=hK.1.choose
  let ho:=hK.1.choose_spec
  let hf:=hK.2.2.1
  let hB:=CompactCoreBoundary.core_boundary_compact Gamma.val.group l hfg hnc
  let C:=CoreCover.coreDomain Gamma.val.group
  let hi:=FGCore.core_invariant Gamma.val.group l
  let hc:=CoreCover.coreDomain_closed Gamma.val.group
  let hv:=CoreCover.coreDomain_convex Gamma.val.group
  let Delta:=wallEvenSL l.group C o ho
  let F:=CoreDoubleSeam.seamClasses l.group C hi hc hv hgeo o ho hB
  let :=wallEvenSL_discrete l.group C hi hc hv hgeo o ho
  let :=wallEvenSL_free l.group C hi hc hv hgeo o ho
  have hs:=CoreDoubleSeam.seamClasses_simple l.group C hi hc hv hgeo o ho hB
  have hd:=CoreDoubleSeam.seamClasses_disjoint l.group C hi hc hv hgeo o ho hB
  have hz:=CoreDoubleSeam.interior_subset_cutOpen l.group C hi hc hv hgeo o ho hB ho
  have hfin:=CoreCatalogue.even_finite_area l.group C hi hc hv hgeo o ho hf
  have hEq : FiniteCut.finiteCutQuotientSurface Delta hfin F hs hd o hz=
      FGCore.coreSurface Gamma.val.group l hfg hnc :=
    (realizedCore_cutSurface Gamma l hgeo o ho hB hf).trans
      (finitely_generated_core_eq_realizedCore Gamma l hfg hnc).symm
  have hAll:=hM Delta hfin F hs hd o hz
  dsimp only at hAll
  rw [hEq] at hAll
  exact hAll (finitely_generated_core_regularity Gamma l hfg hnc)
    (finitely_generated_core_domain_source Gamma l hfg hnc) Gamma
    (finitely_generated_core_sourceDeck Gamma l hfg hnc) m beta j f K hfK
end WP.V5.SignedWP
