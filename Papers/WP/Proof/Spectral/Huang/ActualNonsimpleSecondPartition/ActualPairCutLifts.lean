import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleSecondPartition.PairFibre
import Papers.WP.Proof.Local.ActualCutFillingPrimitive.Interior
import Papers.WP.Proof.Critical.ShortConfigurationIntrinsicSimpleLift
import Papers.WP.Proof.Critical.PantsClusterEmbedding

/-! The actual two primitive slots lift independently into the same finite
cut component, retaining nonsimplicity, intersection and the original lengths. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace WP.V5.NSSecond

open Set
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.Critical.ShortConfiguration WP.Critical.PantsCluster
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Stage1
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.IntrinsicULift
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
  FiniteCut.OriginalBD FiniteCut.IntrinsicBoundary
open WP.V5.CutFillingPrimitive
open scoped UpperHalfPlane MatrixGroups

set_option maxHeartbeats 2300000 in
-- The proof transports the intrinsic and ambient traces through the original cut.
open scoped Classical in
private theorem intrinsic_projection_simple_of_interior
    {B : BorderedGeometry.{u, v}} (Q : IntrinsicPiece B) (α : Q.model.curves.Primitive)
    (hInterior : Q.model.curves.trace α ⊆ intrinsicInterior Q.model)
    (hSimple : SimpleTrace Q.model α) : SimpleTrace B (Q.primitiveProjection α) := by
  obtain ⟨phase,rev,hAxis⟩ := Q.axis_map α
  let shift := if rev then phase else -phase
  let γ := Q.primitiveProjection α
  let f := curveParam Q.model α
  let g := curveParam B γ
  have hParam (s : ℝ) : Q.point (f (if rev then shift-s else shift+s)) = g s := by
    have h := hAxis (if rev then shift-s else shift+s)
    cases rev
    · simp only [Bool.false_eq_true,ite_false,shift] at h ⊢
      simpa only [show phase+(-phase+s) = s by ring] using h
    · simp only [ite_true,shift] at h ⊢
      simpa only [show phase-(phase-s) = s by ring] using h
  have hIn (s : ℝ) : f (if rev then shift-s else shift+s) ∈ intrinsicInterior Q.model :=
    hInterior ⟨_,mem_range_self _,rfl⟩
  have hPeriod0 := (Q.model.curves.representative α).period_pos
  have hInj := periodic_injOn_ico_phase f (Q.model.curves.length α) hPeriod0
    (curveParam_periodic Q.model α) hSimple shift rev
  intro s hs t ht hEq
  exact hInj (by simpa only [γ,Q.length_preserved α] using hs)
    (by simpa only [γ,Q.length_preserved α] using ht)
    (Q.interior_injective (hIn s) (hIn t) ((hParam s).trans (hEq.trans (hParam t).symm)))

variable (B : BorderedGeometry.{u, v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface))
open scoped Classical in
local instance cutDiscrete : DiscreteTopology l.group := source_lift_discrete B.surface l
open scoped Classical in
local instance cutFree : IsCancelSMul l.group ℍ := source_lift_free B.surface l

variable (F : Finset (Classes.Primitive l.group))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
    (Ico 0 (Classes.length l.group c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace l.group c) (Classes.trace l.group d))
  (z : ℍ) (hz : z ∈ cutOpen l.group F)

local notation "Q" =>
  sourcePiece B hc l (intrinsicPiece l.group F z hz (source_lift_finite_area B.surface hc l) hs hd)

set_option maxHeartbeats 2300000 in
-- Uniqueness compares the dependent lifts of both original primitives.
open scoped Classical in
/-- An ambient ordered intersection pair supported inside the original
open component has exactly one ordered intrinsic primitive lift. The two
slots remain distinct as slots even when their physical images coincide. -/
theorem actual_cut_nonsimple_pair_unique_lift (p : IntersectingPair B)
    (hA : B.curves.trace p.val.1.val ⊆ (Q).point '' intrinsicInterior (Q).model)
    (hB : B.curves.trace p.val.2.val ⊆ (Q).point '' intrinsicInterior (Q).model) :
    ∃! q : IntersectingPair (Q).model,
      (Q).primitiveProjection q.val.1.val = p.val.1.val ∧
        (Q).primitiveProjection q.val.2.val = p.val.2.val := by
  obtain ⟨a,ha,haUnique⟩ := sourcePiece_unique_interior_lift B hc l F hs hd z hz
    p.val.1.val p.val.1.property hA
  obtain ⟨b,hb,hbUnique⟩ := sourcePiece_unique_interior_lift B hc l F hs hd z hz
    p.val.2.val p.val.2.property hB
  have hNA : ¬SimpleTrace (Q).model a.val := fun h =>
    p.val.1.property (ha ▸ intrinsic_projection_simple_of_interior Q a.val a.property h)
  have hNB : ¬SimpleTrace (Q).model b.val := fun h =>
    p.val.2.property (hb ▸ intrinsic_projection_simple_of_interior Q b.val b.property h)
  have hI : ¬Disjoint ((Q).model.curves.trace a.val) ((Q).model.curves.trace b.val) := by
    rw [Set.not_disjoint_iff_nonempty_inter]
    obtain ⟨y,hyA,hyB⟩ := Set.not_disjoint_iff_nonempty_inter.mp p.property
    rw [← ha,intrinsicPiece_trace_projection Q a.val] at hyA
    rw [← hb,intrinsicPiece_trace_projection Q b.val] at hyB
    obtain ⟨x,hx,rfl⟩ := hyA
    obtain ⟨x',hx',he⟩ := hyB
    have hxx' := (Q).interior_injective (b.property hx') (a.property hx) he
    exact ⟨x,hx,hxx' ▸ hx'⟩
  let q : IntersectingPair (Q).model := ⟨(⟨a.val,hNA⟩,⟨b.val,hNB⟩),hI⟩
  refine ⟨q,⟨ha,hb⟩,?_⟩
  intro r hr
  have hIA :=
    sourcePiece_nonsimple_interior B hc l F hs hd z hz r.val.1.val (hr.1.symm ▸ p.val.1.property)
  have hIB :=
    sourcePiece_nonsimple_interior B hc l F hs hd z hz r.val.2.val (hr.2.symm ▸ p.val.2.property)
  have hLift1 := haUnique ⟨r.val.1.val,hIA⟩ hr.1
  have hLift2 := hbUnique ⟨r.val.2.val,hIB⟩ hr.2
  have h₁ : r.val.1.val = a.val := congrArg Subtype.val hLift1
  have h₂ : r.val.2.val = b.val := congrArg Subtype.val hLift2
  apply Subtype.ext
  exact Prod.ext (Subtype.ext h₁) (Subtype.ext h₂)

end WP.V5.NSSecond
