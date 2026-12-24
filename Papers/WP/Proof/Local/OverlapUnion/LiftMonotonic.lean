import Papers.WP.Proof.Local.FilledComponent.BasedCarrier

noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane Classical Pointwise
universe u v w
namespace WP.V5.Stage1.OverlapUnion

/-- A nested connected lift preserves genuine subgroup inclusions. This is
proved from actual component maximality and invariant ambient topology;
set stabilizers are not assumed monotone in arbitrary sets. -/
theorem component_stabilizer_mono {X : Type u} [TopologicalSpace X]
    {G : Type v} [Group G] [MulAction G X] [ContinuousConstSMul G X]
    (U V : Set X) (hUV : U ⊆ V) (hV : ∀ g : G, g • V = V)
    (z : X) (hz : z ∈ U) :
    MulAction.stabilizer G (connectedComponentIn U z) ≤
      MulAction.stabilizer G (connectedComponentIn V z) := by
  have hzV := hUV hz
  have hSmall : connectedComponentIn U z ⊆ connectedComponentIn V z :=
    connectedComponentIn_mono z hUV
  have hSub (g : G) (hg : g ∈ MulAction.stabilizer G (connectedComponentIn U z)) :
      g • connectedComponentIn V z ⊆ connectedComponentIn V z := by
    have hgEq : g • connectedComponentIn U z = connectedComponentIn U z := hg
    have hgz : g • z ∈ connectedComponentIn V z :=
      hSmall (hgEq.subset ⟨z,mem_connectedComponentIn hz,rfl⟩)
    have hImage : g • connectedComponentIn V z ⊆ connectedComponentIn V (g • z) := by
      apply (isPreconnected_connectedComponentIn.image (fun x => g • x)
        (continuous_const_smul g).continuousOn).subset_connectedComponentIn
        (mem_image_of_mem _ (mem_connectedComponentIn hzV))
      rintro _ ⟨x,hx,rfl⟩
      exact (hV g).subset ⟨x,connectedComponentIn_subset V z hx,rfl⟩
    exact hImage.trans_eq (connectedComponentIn_eq hgz).symm
  intro g hg
  change g • connectedComponentIn V z = connectedComponentIn V z
  apply Subset.antisymm (hSub g hg)
  intro x hx
  refine ⟨g⁻¹ • x,hSub g⁻¹ ((MulAction.stabilizer G (connectedComponentIn U z)).inv_mem hg)
    ⟨x,hx,rfl⟩,smul_inv_smul g x⟩

open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BasedCarrier WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries
open WP.V5.Local.FilledComponent

/-- Inclusions of actual physical regions induce inclusions of their
actual lift-component stabilizers at the same sheet point. The invariance
of the larger preimage is proved from the SAME source covering fibres. -/
theorem actual_preimage_component_stabilizer_mono (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain = univ) (h : DeckRegularity B.surface)
    (U V : Set B.surface.Point) (hUV : U ⊆ V) (z : ℍ) (hz : B.surface.project z ∈ U) :
    MulAction.stabilizer (Deck (sourceGroup B.surface h))
      (connectedComponentIn (B.surface.project ⁻¹' U) z) ≤
    MulAction.stabilizer (Deck (sourceGroup B.surface h))
      (connectedComponentIn (B.surface.project ⁻¹' V) z) := by
  have hproj (g : Deck (sourceGroup B.surface h)) (x : ℍ) :
      B.surface.project ((g : PSL2) • x) = B.surface.project x :=
    ((sourceProjection_eq_iff B.surface hc h x ((g : PSL2) • x)).mpr ⟨g,rfl⟩).symm
  apply component_stabilizer_mono _ _ (preimage_mono hUV) ?_ z hz
  intro g
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    change B.surface.project ((g : PSL2) • x) ∈ V
    rw [hproj]
    exact hx
  · intro x hx
    refine ⟨(g⁻¹ : Deck (sourceGroup B.surface h)) • x,?_,smul_inv_smul g x⟩
    change B.surface.project (((g⁻¹ : Deck (sourceGroup B.surface h)) : PSL2) • x) ∈
      V
    rw [hproj]
    exact hx

/-- Existing word-cluster objects specialize the actual physical-region
monotonicity theorem without moving their definitions or changing groups. -/
theorem actual_lifted_support_stabilizer_mono (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain = univ) (h : DeckRegularity B.surface)
    (W V : Finset PSL2) (D : WordRootFamily (sourceGroup B.surface h) W)
    (E : WordRootFamily (sourceGroup B.surface h) V)
    (P Q : SupportingPieceClassics B hc)
    (s : SupportCluster B hc h W D) (t : SupportCluster B hc h V E)
    (hST : filledInterior B hc h W D P s ⊆ filledInterior B hc h V E Q t)
    (z : ℍ) (hz : z ∈ liftedInterior B hc h W D P s) :
    liftedSupportStabilizer B hc h W D P s z ≤ liftedSupportStabilizer B hc h V E Q t z :=
  actual_preimage_component_stabilizer_mono B hc h _ _ hST z hz

end WP.V5.Stage1.OverlapUnion
