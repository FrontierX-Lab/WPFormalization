import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleSecondPartition.ActualPairCutSupport

/-! Exact signed pair weights on the same original ambient carrier fibre. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace WP.V5.NSSecond

open Set
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry
open WP.Critical.ShortConfiguration WP.Critical.PantsCluster
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.SupportConjugation WP.V5.Stage1.CoherentLift
open WP.V5.CutFillingPrimitive WP.V5.CutFullSupport
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open scoped UpperHalfPlane MatrixGroups

open scoped Classical in
private def projected_intersection_pair {B : BorderedGeometry.{u, v}}
    (Q : IntrinsicPiece B) (p : IntersectingPair Q.model) : IntersectingPair B := by
  refine ⟨(⟨Q.primitiveProjection p.val.1.val,?_⟩,⟨Q.primitiveProjection p.val.2.val,?_⟩),?_⟩
  · exact fun h => p.val.1.property (intrinsicPiece_simple_of_projection_simple Q p.val.1.val h)
  · exact fun h => p.val.2.property (intrinsicPiece_simple_of_projection_simple Q p.val.2.val h)
  · change ¬Disjoint (B.curves.trace (Q.primitiveProjection p.val.1.val))
      (B.curves.trace (Q.primitiveProjection p.val.2.val))
    rw [Set.not_disjoint_iff_nonempty_inter,
      intrinsicPiece_trace_projection,intrinsicPiece_trace_projection]
    obtain ⟨x,h₁,h₂⟩ := Set.not_disjoint_iff_nonempty_inter.mp p.property
    exact ⟨Q.point x,⟨x,h₁,rfl⟩,⟨x,h₂,rfl⟩⟩

open scoped Classical in
private theorem pair_cutoff_iff {B : BorderedGeometry.{u, v}} (T : ℝ) (p : IntersectingPair B) :
    p ∈ pairCatalogue B T ↔ B.curves.length p.val.1.val ≤ T ∧ B.curves.length p.val.2.val ≤ T := by
  rw [mem_pairCatalogue]
  simp only [nonsimpleCatalogue,Finset.mem_subtype,B.curves.mem_short]
  rfl

variable (B : BorderedGeometry.{u, v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface))
open scoped Classical in
local instance pairFibreDiscrete : DiscreteTopology l.group := source_lift_discrete B.surface l
open scoped Classical in
local instance pairFibreFree : IsCancelSMul l.group ℍ := source_lift_free B.surface l

variable (F : Finset (Classes.Primitive l.group))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
    (Ico 0 (Classes.length l.group c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace l.group c) (Classes.trace l.group d))
  (z : ℍ) (hz : z ∈ cutOpen l.group F)

local notation "Q" => originalPiece B hc l F hs hd z hz

set_option maxHeartbeats 2200000 in
-- The signed sum is reindexed by the two intrinsic lifts and their original carrier.
open scoped Classical in
/-- The actual signed full-core pair sum on the original cut equals the
exact ambient fibre, including both ordered slots and the coincidence
terms. The same original primitive weight is used in each slot. -/
theorem actual_intrinsic_signed_pair_sum_eq_union_fibre
    (J : IntersectingPair B → Set B.surface.Point)
    (hJ : ∀ p : IntersectingPair B, ∃ P : SupportingPieceData B {p.val.1.val, p.val.2.val},
      P.piece.point '' intrinsicInterior P.piece.model = J p)
    (f g : ℝ → ℝ) (T : ℝ) :
    (∑ q ∈ (pairCatalogue (Q).model T).filter (fun q => graphHullFillsDomain (Q).model.surface
      (carrier (Q).model ({q.val.1.val,q.val.2.val} : Finset (Q).model.curves.Primitive))),
        primitiveWeight (Q).model f T q.val.1.val * primitiveWeight (Q).model g T q.val.2.val) =
      unionPairFibre B J ((Q).point '' intrinsicInterior (Q).model) f g T := by
  let I := (Q).point '' intrinsicInterior (Q).model
  let proj := projected_intersection_pair Q
  have hIn (a : {γ : (Q).model.curves.Primitive // ¬SimpleTrace (Q).model γ}) :
      (Q).model.curves.trace a.val ⊆ intrinsicInterior (Q).model :=
    sourcePiece_nonsimple_interior B hc l F hs hd z hz a.val
      (fun h => a.property (intrinsicPiece_simple_of_projection_simple Q a.val h))
  unfold unionPairFibre
  apply Finset.sum_bij (fun q _ => proj q)
  · intro q hq
    obtain ⟨hShort,hFull⟩ := Finset.mem_filter.mp hq
    obtain ⟨P,hImage⟩ := hJ (proj q)
    refine Finset.mem_filter.mpr ⟨?_,hImage.symm.trans ?_⟩
    · apply (pair_cutoff_iff T (proj q)).mpr
      change B.curves.length ((Q).primitiveProjection q.val.1.val) ≤ T ∧
        B.curves.length ((Q).primitiveProjection q.val.2.val) ≤ T
      simpa only [(Q).length_preserved] using (pair_cutoff_iff T q).mp hShort
    · exact (actual_cut_pair_full_hull_iff_support_image B hc l F hs hd z hz (proj q) P
        q.val.1.val q.val.2.val rfl rfl).mp hFull
  · intro a _ b _ hab
    have e₁ := congrArg (fun q : IntersectingPair B => q.val.1.val) hab
    have e₂ := congrArg (fun q : IntersectingPair B => q.val.2.val) hab
    have h₁ := sourcePiece_projection_injOn_interior B hc l F hs hd z hz
      (hIn a.val.1) (hIn b.val.1) e₁
    have h₂ := sourcePiece_projection_injOn_interior B hc l F hs hd z hz
      (hIn a.val.2) (hIn b.val.2) e₂
    apply Subtype.ext
    exact Prod.ext (Subtype.ext h₁) (Subtype.ext h₂)
  · intro p hp
    obtain ⟨hShort,hImage⟩ := Finset.mem_filter.mp hp
    obtain ⟨P,hPI⟩ := hJ p
    have hP : P.piece.point '' intrinsicInterior P.piece.model = I := hPI.trans hImage
    obtain ⟨q,hq,_⟩ := actual_cut_nonsimple_pair_unique_lift B hc l F hs hd z hz p
      (hP.subset.trans' (P.contains p.val.1.val (by simp)))
      (hP.subset.trans' (P.contains p.val.2.val (by simp)))
    have hProj : proj q = p := Subtype.ext (Prod.ext (Subtype.ext hq.1) (Subtype.ext hq.2))
    refine ⟨q,Finset.mem_filter.mpr ⟨?_,?_⟩,hProj⟩
    · apply (pair_cutoff_iff T q).mpr
      have hA := ((Q).length_preserved q.val.1.val).symm.trans (congrArg B.curves.length hq.1)
      have hB := ((Q).length_preserved q.val.2.val).symm.trans (congrArg B.curves.length hq.2)
      have hShort' := (pair_cutoff_iff T p).mp hShort
      exact ⟨hA.trans_le hShort'.1,hB.trans_le hShort'.2⟩
    · exact (actual_cut_pair_full_hull_iff_support_image B hc l F hs hd z hz p P
        q.val.1.val q.val.2.val hq.1 hq.2).mpr hP
  · intro q _
    change primitiveWeight (Q).model f T q.val.1.val * primitiveWeight (Q).model g T q.val.2.val =
      primitiveWeight B f T ((Q).primitiveProjection q.val.1.val) *
        primitiveWeight B g T ((Q).primitiveProjection q.val.2.val)
    simp only [primitiveWeight,(Q).length_preserved]

end WP.V5.NSSecond
