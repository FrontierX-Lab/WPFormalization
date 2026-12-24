import Papers.WP.Proof.Tight.JointCuspCylinder
import Papers.WP.Proof.Local.BorderedSource.ReferenceJordanChart
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualFilledReferenceSphere
import Papers.WP.Proof.Topology.PlanarMarkedPointMotion

/-! Place a missing finite cusp at the center of the actual Jordan disk. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.CuspDisk
open Set Function MeasureTheory External
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.CutTree WP.V5.Local.CuspLabels
open WP.V5.Local.MarkedReference WP.V5.Stage1.DisjointCarriers
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.BoundaryRelabelProposal WP.V5.Local.CoreMarking WP.V5.ActualCutFibre WP.V5.ReindexedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
open TightMoments WP.V5.Stage1.CoherentLift
open Protected CuspDefect CuspShore

open PrunedWeights WP.V5.Local.BorderedWP CuspAxisTest
open CuspChallenge WP.V5.Local.BasedCarrier
open scoped unitInterval
open CuspOrient CuspStraight CuspAtlas CuspPassage CuspSecant
open WP.V5.Local.Statements CuspPartition CuspInner
open CuspLens
open Metric
open WP.External.ShortLoopStraighteningGeometry WP.External.ShortComplementaryRegionGeometry
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Spectral.PlanarCutoffs
open WP.Topology.PlanarJordanBridge WP.Topology.SimpleLoopPrimitive

lemma circle (t : I) : ‖(circleParam t.val).val‖ = 1 :=
  mem_sphere_zero_iff_norm.mp (circleParam t.val).property

theorem move (p : ℂ) (hp : ‖p‖ < 1) :
    ∃ M : ℂ ≃ₜ ℂ, M p = 0 ∧ ∀ t : I, M (circleParam t.val).val = (circleParam t.val).val := by
  let a : Unit → ℂ := fun _ => p
  let b : Unit → ℂ := fun _ => 0
  obtain ⟨M, K, _, hK, hFix, hM⟩ :=
    WP.Topology.PlanarMarkedPointMotion.exists_unit_disk_homeomorph_matching_marks
      ∅ finite_empty a b (fun _ _ _ => Subsingleton.elim _ _) (fun _ _ _ => Subsingleton.elim _ _)
      (fun _ => ⟨by simpa only [mem_ball, dist_zero_right] using hp, notMem_empty _⟩)
      (fun _ => ⟨mem_ball_self zero_lt_one, notMem_empty _⟩)
  refine ⟨M, hM (), fun t => hFix ?_⟩
  intro h
  exact (circle t).not_lt (by simpa only [mem_ball, dist_zero_right] using (hK h).1)

variable {R : CofiniteSurfaceGroup} {n : ℕ} (Q : PeripheralSystem R.val (n + 1))
  (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

local notation "Δ" => l.group
local notation "Old" => WP.Geometry.HyperbolicModel.OrbitSurface Δ
local notation "π₀" => WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ
local notation "p₀" => newPoint Δ (peripheralCuspClassEquiv R.val l Q (Fin.last n))
local notation "T" => {p : FilledPoint Δ // p ≠ p₀}
local notation "B" => closedBall (0 : ℂ) 1

def curve (γ : C(I, ℍ)) (h : (π₀) (γ 0) = (π₀) (γ 1)) (E : (T) ≃ₜ ℂ) :
    ClosedLoop ℂ where
  map := ⟨fun t => E (oldInPlane Q l ((π₀) (γ t))),
    E.continuous.comp ((continuous_oldInPlane Q l).comp
      ((OrbitSurface.continuous_projection (Δ)).comp γ.continuous))⟩
  closed := congrArg (fun x => E (oldInPlane Q l x)) h

lemma injective (E : (T) ≃ₜ ℂ) : Injective (fun x : Old => E (oldInPlane Q l x)) := by
  intro x y h
  apply (oldPoint_isOpenEmbedding (Δ)).injective
  exact congrArg Subtype.val (E.injective h)

theorem straighten (γ : C(I, ℍ)) (h : (π₀) (γ 0) = (π₀) (γ 1))
    (hs : InjOn ((π₀) ∘ γ) (Ico (0 : I) 1)) (E : (T) ≃ₜ ℂ) :
    ∃ D : (T) ≃ₜ ℂ, ∀ t : I, D (oldInPlane Q l ((π₀) (γ t))) = (circleParam t.val).val := by
  let f := curve Q l γ h E
  have hf : f.Simple := fun _ hu _ hv he => hs hu hv (injective Q l E he)
  obtain ⟨A, hA⟩ := WP.Topology.PlanarJordan.extend_circle (sphereMap f) (sphereMap_injective f hf)
  refine ⟨E.trans A.symm, fun t => ?_⟩
  change A.symm (f.map t) = _
  apply A.injective
  rw [A.apply_symm_apply, hA, sphereMap_circleParam]

set_option maxHeartbeats 1100000 in
-- Otherwise the whole closed disk lifts, including the closed boundary.
theorem inside (γ : C(I, ℍ)) (hne : γ 0 ≠ γ 1) (D : (T) ≃ₜ ℂ)
    (h : ∀ t : I, D (oldInPlane Q l ((π₀) (γ t))) = (circleParam t.val).val) :
    ∃ i : Fin n, ‖D (labelInPlane Q l i)‖ < 1 := by
  by_contra hn
  let p := fun i => D (labelInPlane Q l i)
  have hAvoid (z : B) : z.val ∉ range p := by
    rintro ⟨i, hi⟩
    have hle : ‖p i‖ ≤ 1 := by simpa only [hi, ← dist_zero_right] using mem_closedBall.mp z.property
    rcases hle.eq_or_lt with he | he
    · let u : sphere (0 : ℂ) 1 := ⟨p i, mem_sphere_zero_iff_norm.mpr he⟩
      obtain ⟨t, ht, ht'⟩ := circleParam_surjOn (mem_univ u)
      have hOld : p i ∈ range (fun x : Old => D (oldInPlane Q l x)) :=
        ⟨_, (h ⟨t, ht⟩).trans (congrArg Subtype.val ht')⟩
      rw [reference_old_plane_range Q l D] at hOld
      exact hOld (mem_range_self i)
    exact hn ⟨i, he⟩
  let E := actual_reference_punctured_plane Q l D
  let F : C((B), Old) :=
    ⟨fun z => E.symm ⟨z.val, hAvoid z⟩,
      E.symm.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  let β : C(I, (B)) :=
    ⟨fun t => ⟨(circleParam t.val).val, mem_closedBall.mpr (by
      rw [dist_zero_right, circle])⟩,
      (continuous_subtype_val.comp
        (continuous_circleParam.comp continuous_subtype_val)).subtype_mk _⟩
  have hβ (t : I) : F (β t) = (π₀) (γ t) := by
    apply E.injective
    change E (E.symm _) = _
    rw [E.apply_symm_apply]
    exact Subtype.ext (h t).symm
  let _ : ContractibleSpace (B) := (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  let _ : LocallyPathConnectedSpace (B) := (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  have hc := OrbitSurface.projection_isCoveringMap (Δ)
  obtain ⟨G, ⟨hG₀, hG⟩, _⟩ :=
    hc.existsUnique_continuousMap_lifts F (β 0) (γ 0) (hβ 0).symm
  have hγ : G ∘ β = γ := hc.eq_of_comp_eq (G.continuous.comp β.continuous) γ.continuous
    (funext fun t => (congrFun hG (β t)).trans (hβ t)) 0 hG₀
  have hEnds : β 0 = β 1 := by
    apply Subtype.ext
    change (circleParam 0).val = (circleParam 1).val
    rw [circleParam_closes]
  exact hne (hG₀.symm.trans ((congrArg G hEnds).trans (congrFun hγ 1)))

theorem normalize (A : ReferencePants R Q 0)
    (γ : C(I, ℍ)) (h : (π₀) (γ 0) = (π₀) (γ 1)) (hne : γ 0 ≠ γ 1)
    (hs : InjOn ((π₀) ∘ γ) (Ico (0 : I) 1)) :
    ∃ (D : (T) ≃ₜ ℂ) (i : Fin n), D (labelInPlane Q l i) = 0 ∧
      ∀ t : I, D (oldInPlane Q l ((π₀) (γ t))) = (circleParam t.val).val := by
  obtain ⟨E⟩ := actual_reference_punctured_filling_plane Q l A (Fin.last n)
  obtain ⟨D, hD⟩ := straighten Q l γ h hs E
  obtain ⟨i, hi⟩ := inside Q l γ hne D hD
  obtain ⟨M, hM, hM'⟩ := move _ hi
  exact ⟨D.trans M, i, hM, fun t => (congrArg M (hD t)).trans (hM' t)⟩

end WP.V5.GenuineChildCut.CuspDisk
end
