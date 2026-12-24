import Papers.WP.Proof.Geometry.ActualFinitePrimitive.Network
import Papers.WP.Proof.External.ShortSupportingPieceGeometry

/-! The SAME finite primitive set is enumerated exactly once. Empty sets
produce only the honest empty network; no intrinsic piece is created here. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.FinitePrimitive
open Set Finset WP.V5.Local WP.V5.Local.Joint WP.Critical.ShortConfiguration
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry

variable (B : BorderedGeometry.{u,v})

def catalogueTuple (s : Finset B.curves.Primitive) (i : Fin s.card) : B.curves.Primitive :=
  ((s.equivFin).symm i).val

theorem catalogueTuple_injective (s : Finset B.curves.Primitive) :
    Function.Injective (catalogueTuple B s) := by
  intro i j he
  apply (s.equivFin).symm.injective
  exact Subtype.ext he

lemma catalogueTuple_mem (s : Finset B.curves.Primitive) (i : Fin s.card) : catalogueTuple B s i ∈ s :=
  ((s.equivFin).symm i).property

lemma catalogueTuple_surjective (s : Finset B.curves.Primitive) {δ : B.curves.Primitive} (hδ : δ ∈ s) :
    ∃ i, catalogueTuple B s i = δ := by
  refine ⟨s.equivFin ⟨δ, hδ⟩, ?_⟩
  exact congrArg Subtype.val ((s.equivFin).symm_apply_apply ⟨δ, hδ⟩)

variable (hc : B.surface.domain = univ) (l : SL2Lift (sourceDeck B.surface))

def catalogueNetwork (s : Finset B.curves.Primitive) : EmbeddedNetwork.{u,0} B.surface.Point :=
  actualFamilyNetwork B hc l (catalogueTuple B s) (catalogueTuple_injective B s)

/-- Exact finite-set carrier, including the actual empty case. -/
theorem catalogueNetwork_support (s : Finset B.curves.Primitive) :
    (catalogueNetwork B hc l s).support = carrier B s := by
  rw [catalogueNetwork, actualFamilyNetwork_support]
  ext p
  constructor
  · intro hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    exact mem_iUnion₂.mpr ⟨catalogueTuple B s i, catalogueTuple_mem B s i, hi⟩
  · intro hp
    obtain ⟨δ, hδ, hpδ⟩ := mem_iUnion₂.mp hp
    obtain ⟨i, rfl⟩ := catalogueTuple_surjective B s hδ
    exact mem_iUnion.mpr ⟨i, hpδ⟩

/-- The original set's connectedness is retained as an honest normal
hypothesis, never manufactured from an empty or disconnected graph. -/
theorem catalogueNetwork_preconnected (s : Finset B.curves.Primitive)
    (hconn : IsPreconnected (carrier B s)) :
    PreconnectedSpace (catalogueNetwork B hc l s).support := by
  apply isPreconnected_iff_preconnectedSpace.mp
  rw [catalogueNetwork_support]
  exact hconn

theorem catalogueNetwork_axis (s : Finset B.curves.Primitive) :
    ∀ e : (catalogueNetwork B hc l s).Edge, ∃ a : ℝ → ℍ, Isometry a ∧
      ∀ t, (catalogueNetwork B hc l s).curve e t = B.surface.project (a t) :=
  actualFamilyNetwork_axis B hc l (catalogueTuple B s) (catalogueTuple_injective B s)

end WP.V5.Stage1.FinitePrimitive
