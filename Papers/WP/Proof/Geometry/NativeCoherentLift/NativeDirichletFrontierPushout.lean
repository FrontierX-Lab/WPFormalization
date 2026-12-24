import Papers.WP.Proof.Geometry.NativeCoherentLift.NativeDirichletCellSurjection
import Papers.WP.Proof.Geometry.NativeCoherentLift.NativeDirichletSideContacts
import Mathlib.AlgebraicTopology.RelativeCellComplex.AttachCells
import Mathlib.Topology.Category.TopCat.Basic

/-! The actual compact projective quotient is the pushout of its actual
Dirichlet frontier attachment, already before classifying the sides. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology CategoryTheory CategoryTheory.Limits
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.CoherentLift
open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Stage1.NativeQuotient WP.V5.Local.ConformalWitness.CompactTopology
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet

variable (Γ : Subgroup PSL2)

/-- The entire original frontier is taken inside the actual closed cell. -/
def nativeDirichletFrontier : Set (nativeClosedDirichlet Γ) :=
  {x | klein x.val ∈ frontier (klein '' nativeClosedDirichlet Γ)}

variable [DiscreteTopology Γ] (hTF : TorsionFree Γ)

def nativeDirichletCellProjection :
    C(nativeClosedDirichlet Γ, OrbitSurface (nativeSurfaceGroup Γ hTF)) :=
  ⟨fun x => projection (nativeSurfaceGroup Γ hTF) x.val,
    (continuous_projection _).comp continuous_subtype_val⟩

/-- The true skeleton is precisely the image of this same Dirichlet frontier. -/
def nativeDirichletSkeleton : Set (OrbitSurface (nativeSurfaceGroup Γ hTF)) :=
  nativeDirichletCellProjection Γ hTF '' nativeDirichletFrontier Γ

def nativeDirichletBoundaryInclusion :
    TopCat.of (nativeDirichletFrontier Γ) ⟶ TopCat.of (nativeClosedDirichlet Γ) :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

def nativeDirichletSkeletonInclusion :
    TopCat.of (nativeDirichletSkeleton Γ hTF) ⟶ TopCat.of (OrbitSurface (nativeSurfaceGroup Γ hTF)) :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

def nativeDirichletFrontierProjection :
    TopCat.of (nativeDirichletFrontier Γ) ⟶ TopCat.of (nativeDirichletSkeleton Γ hTF) :=
  TopCat.ofHom ⟨fun x => ⟨nativeDirichletCellProjection Γ hTF x.val, mem_image_of_mem _ x.property⟩,
    ((nativeDirichletCellProjection Γ hTF).continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- The quotient is the pushout of attaching the actual compact cell along
its complete original frontier. Distinct fibers occur on that frontier. -/
theorem nativeDirichlet_frontier_pushout
    [CompactSpace (OrbitSurface (nativeSurfaceGroup Γ hTF))] :
    IsPushout (nativeDirichletFrontierProjection Γ hTF) (nativeDirichletBoundaryInclusion Γ)
      (nativeDirichletSkeletonInclusion Γ hTF) (TopCat.ofHom (nativeDirichletCellProjection Γ hTF)) := by
  classical
  let O := OrbitSurface (nativeSurfaceGroup Γ hTF)
  let K := nativeClosedDirichlet Γ
  let B := nativeDirichletFrontier Γ
  let X := nativeDirichletSkeleton Γ hTF
  let q := nativeDirichletCellProjection Γ hTF
  let p := nativeDirichletFrontierProjection Γ hTF
  let j := nativeDirichletBoundaryInclusion Γ
  let k := nativeDirichletSkeletonInclusion Γ hTF
  let : CompactSpace K := isCompact_iff_compactSpace.mp (compact_native_closed_dirichlet_finite Γ hTF).1
  let : T2Space O := native_t2Space (nativeSurfaceGroup Γ hTF)
  have hSurj : Function.Surjective q := native_closed_dirichlet_projection_surjective Γ hTF
  have hQ : IsQuotientMap q := IsQuotientMap.of_surjective_continuous hSurj q.continuous
  let pre (x : O) : K := Classical.choose (hSurj x)
  have hPre (x : O) : q (pre x) = x := Classical.choose_spec (hSurj x)
  have hSquare : p ≫ k = j ≫ TopCat.ofHom q := rfl
  have hFiber (s : PushoutCocone p j) (x y : K) (he : q x = q y) : s.inr x = s.inr y := by
    by_cases hxy : x = y
    · rw [hxy]
    have hx : x ∈ B := (native_closed_dirichlet_fibre_frontier Γ hTF x y hxy he).choose_spec.2.2.2.2
    have hy : y ∈ B := (native_closed_dirichlet_fibre_frontier Γ hTF y x (Ne.symm hxy) he.symm).choose_spec.2.2.2.2
    have hp : p ⟨x, hx⟩ = p ⟨y, hy⟩ := Subtype.ext he
    have hComm (z : B) : s.inl (p z) = s.inr z.val := congrArg (fun f => f z) s.condition
    rw [← hComm ⟨x, hx⟩, ← hComm ⟨y, hy⟩, hp]
  let ell (s : PushoutCocone p j) (x : O) : s.pt := s.inr (pre x)
  have hEll (s : PushoutCocone p j) (x : K) : ell s (q x) = s.inr x :=
    hFiber s _ _ (hPre (q x))
  let lift (s : PushoutCocone p j) : TopCat.of O ⟶ s.pt := TopCat.ofHom ⟨ell s, by
    apply hQ.continuous_iff.mpr
    convert s.inr.hom.continuous using 1
    exact funext (hEll s)⟩
  apply IsPushout.of_isColimit' ⟨hSquare⟩
  refine PushoutCocone.IsColimit.mk hSquare lift ?_ ?_ ?_
  · intro s
    ext x
    obtain ⟨y, hy, hp⟩ := x.property
    have hCond : s.inl (p ⟨y, hy⟩) = s.inr y := congrArg (fun f => f (⟨y, hy⟩ : B)) s.condition
    have hx : p ⟨y, hy⟩ = x := Subtype.ext hp
    change ell s x.val = s.inl x
    rw [← hx, hCond]
    exact hEll s y
  · intro s
    ext x
    exact hEll s x
  · intro s m _ hm
    ext x
    obtain ⟨y, rfl⟩ := hSurj x
    calc
      m (q y) = s.inr y := congrArg (fun f => f y) hm
      _ = ell s (q y) := (hEll s y).symm

end WP.V5.Stage1.CoherentLift
