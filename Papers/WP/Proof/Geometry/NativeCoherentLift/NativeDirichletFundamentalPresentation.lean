import Papers.WP.Proof.Geometry.NativeCoherentLift.NativeDirichletAttachment
import Hatcher.VanKampen.CellAttachmentTwo

/-! Apply the ordinary two-cell van Kampen theorem to the true compact
Dirichlet polygon of the original torsion-free projective deck. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology CategoryTheory HomotopicalAlgebra
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.CoherentLift
open WP.V5.Local WP.V5.Local.Representation

variable (Γ : Subgroup PSL2) [DiscreteTopology Γ] (hTF : TorsionFree Γ)
variable [CompactSpace (OrbitSurface (nativeSurfaceGroup Γ hTF))]

/-- The native projected boundary is a path-connected space, since the
standard boundary circle maps onto it through its actual attaching map. -/
theorem nativeDirichletSkeleton_pathConnected : PathConnectedSpace (nativeDirichletSkeleton Γ hTF) := by
  let E := EuclideanSpace ℝ (Fin 2)
  have hRank : 1 < Module.rank ℝ E := by
    rw [← Module.finrank_eq_rank]
    norm_num [E, finrank_euclideanSpace_fin]
  let : PathConnectedSpace (sphere (0 : E) 1) := isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_sphere hRank 0 (by norm_num))
  let d := nativeDirichletDiskBoundary Γ hTF
  let p := nativeDirichletFrontierProjection Γ hTF
  have hp : Function.Surjective p := by
    intro x
    obtain ⟨y, hy, he⟩ := x.property
    exact ⟨⟨y, hy⟩, Subtype.ext he⟩
  let e : sphere (0 : E) 1 ≃ₜ (TopCat.diskBoundary.{0} 2 : Type) := Homeomorph.ulift.symm
  exact (hp.comp (d.surjective.comp e.surjective)).pathConnectedSpace
    (p.hom.continuous.comp (d.continuous.comp e.continuous))

/-- Basepoint transports within the actual Dirichlet skeleton. -/
def nativeDirichletAttachingPaths (x₀ : nativeDirichletSkeleton Γ hTF) :
    ∀ i : (nativeDirichletAttachCells Γ hTF).ι,
      Path x₀ (Hatcher.VanKampen.CellAttachmentCover.attachingFamily
        (nativeDirichletAttachCells Γ hTF) i Hatcher.diskBoundaryTwoBasepoint) := by
  letI := nativeDirichletSkeleton_pathConnected Γ hTF
  exact fun _ => PathConnectedSpace.somePath _ _

/-- Native monodromy at an original projected frontier point. -/
def nativeDirichletSkeletonMonodromy (x₀ : nativeDirichletSkeleton Γ hTF) :
    FundamentalGroup (OrbitSurface (nativeSurfaceGroup Γ hTF)) x₀.val ≃* Γ := by
  let h := native_closed_dirichlet_projection_surjective Γ hTF x₀.val
  let z := h.choose
  have hz : projection (nativeSurfaceGroup Γ hTF) z.val = x₀.val := h.choose_spec
  rw [← hz]
  exact nativeSurface_fundamentalGroup Γ hTF z.val

/-- The actual attachment kernel of the compact native quotient. -/
def nativeDirichletAttachingNormalSubgroup (x₀ : nativeDirichletSkeleton Γ hTF) :
    Subgroup (FundamentalGroup (nativeDirichletSkeleton Γ hTF) x₀) :=
  Hatcher.VanKampen.twoCellAttachingNormalSubgroup
    (nativeDirichletAttachCells Γ hTF) x₀ (nativeDirichletAttachingPaths Γ hTF x₀)

instance (x₀ : nativeDirichletSkeleton Γ hTF) :
    (nativeDirichletAttachingNormalSubgroup Γ hTF x₀).Normal :=
  Hatcher.VanKampen.twoCellAttachingNormalSubgroup_normal
    (nativeDirichletAttachCells Γ hTF) x₀ (nativeDirichletAttachingPaths Γ hTF x₀)

/-- The quotient by the actual Dirichlet attaching loop is the exact
original projective deck. The map is the original inclusion followed by
covering-space monodromy on the corresponding native quotient. -/
def nativeDirichletFundamentalPresentation (x₀ : nativeDirichletSkeleton Γ hTF) :
    FundamentalGroup (nativeDirichletSkeleton Γ hTF) x₀ ⧸
      nativeDirichletAttachingNormalSubgroup Γ hTF x₀ ≃* Γ := by
  letI := nativeDirichletSkeleton_pathConnected Γ hTF
  let c := nativeDirichletAttachCells Γ hTF
  let paths := nativeDirichletAttachingPaths Γ hTF x₀
  letI : (Hatcher.VanKampen.twoCellAttachingNormalSubgroup c x₀ paths).Normal :=
    Hatcher.VanKampen.twoCellAttachingNormalSubgroup_normal c x₀ paths
  let e := Hatcher.fundamentalGroup_quotient_of_attachTwoCells c x₀ paths
  exact e.trans (nativeDirichletSkeletonMonodromy Γ hTF x₀)

@[simp] theorem nativeDirichletFundamentalPresentation_mk (x₀ : nativeDirichletSkeleton Γ hTF)
    (g : FundamentalGroup (nativeDirichletSkeleton Γ hTF) x₀) :
    nativeDirichletFundamentalPresentation Γ hTF x₀
      (QuotientGroup.mk' (nativeDirichletAttachingNormalSubgroup Γ hTF x₀) g) =
    nativeDirichletSkeletonMonodromy Γ hTF x₀
      (FundamentalGroup.map (nativeDirichletSkeletonInclusion Γ hTF).hom x₀ g) := by
  let := nativeDirichletSkeleton_pathConnected Γ hTF
  exact congrArg (nativeDirichletSkeletonMonodromy Γ hTF x₀)
    (Hatcher.fundamentalGroup_quotient_of_attachTwoCells_mk
      (nativeDirichletAttachCells Γ hTF) x₀ (nativeDirichletAttachingPaths Γ hTF x₀) g)

end WP.V5.Stage1.CoherentLift
