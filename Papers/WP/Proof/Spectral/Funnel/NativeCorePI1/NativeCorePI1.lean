import Papers.WP.Proof.Spectral.Funnel.NativeCorePI1.NativeCoreHomeomorphism
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-! The SAME native closed-core map, including boundary points, induces
an actual pi1 bijection into its complete SL quotient. -/
noncomputable section
set_option autoImplicit false
universe u v
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Spectral.NativeCorePI1Proof
open Set WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BorderedSource
open WP.External.HyperbolicPacking WP.Geometry.HyperbolicModel.ConvexDomain
open WP.V5.Spectral.NativeSLPrimitiveProof

lemma homeomorph_pi1_bijective {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X≃ₜY) (x : X) :
    Function.Bijective (FundamentalGroup.map (toContinuousMap e) x) := by
  let E := FundamentalGroupoidFunctor.equivOfHomotopyEquiv e.toHomotopyEquiv
  exact E.fullyFaithfulFunctor.map_bijective (FundamentalGroupoid.mk x) (FundamentalGroupoid.mk x)

lemma core_inclusion_pi1_bijective (Gamma : SurfaceGroup) (l : SL2Lift Gamma.val.group)
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (q : Space l.group (CoreCover.coreDomain Gamma.val.group)) :
    Function.Bijective (FundamentalGroup.map
      (WP.V5.Stage1.CorePI1.orbitInclusion l.group (CoreCover.coreDomain Gamma.val.group)) q) := by
  obtain ⟨z,rfl⟩ := restrictedProjection_surjective l.group (CoreCover.coreDomain Gamma.val.group) q
  exact WP.V5.Stage1.CorePI1.orbitInclusion_pi1_bijective l.group
    (CoreCover.coreDomain Gamma.val.group) (lift_core_invariant Gamma l)
    (CoreCover.coreDomain_convex Gamma.val.group) z

/-- Generic functorial composition, with the literal continuous maps and
basepoint. No abstract group isomorphism replaces the induced map. -/
lemma pi1_map_comp_bijective {X : Type u} {Y Z : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] (f : C(X,Y)) (g : C(Y,Z)) (x : X)
    (hf : Function.Bijective (FundamentalGroup.map f x))
    (hg : Function.Bijective (FundamentalGroup.map g (f x))) :
    Function.Bijective (FundamentalGroup.map (g.comp f) x) := by
  have he : (FundamentalGroup.map (g.comp f) x : _→_)=
      (FundamentalGroup.map g (f x)) ∘ (FundamentalGroup.map f x) := by
    funext a
    exact Path.Homotopic.Quotient.map_comp
  rw [he]
  exact hg.comp hf

theorem nativeCoreSLMap_pi1_bijective {S : QuotientSurface.{u}} {Gamma Lambda : SurfaceGroup}
    (CS : CoreCoordinateRealization S Gamma) (C : PSL2)
    (hC : Gamma.val.group.map (MulAut.conj C).toMonoidHom=Lambda.val.group)
    (l : SL2Lift Lambda.val.group) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (p : S.Point) : Function.Bijective (FundamentalGroup.map (nativeCoreSLMap CS C hC l) p) := by
  rw [nativeCoreSLMap_factorization]
  exact pi1_map_comp_bijective (toContinuousMap (nativeCoreSLHomeomorph CS C hC l))
    (WP.V5.Stage1.CorePI1.orbitInclusion l.group (CoreCover.coreDomain Lambda.val.group)) p
    (homeomorph_pi1_bijective (nativeCoreSLHomeomorph CS C hC l) p)
    (core_inclusion_pi1_bijective Lambda l _)

end WP.V5.Spectral.NativeCorePI1Proof
