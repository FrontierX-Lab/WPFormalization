import Papers.WP.Proof.Topology.ActualMarkedCoreCircleLabels
import Papers.WP.Proof.Topology.StandardOrientableGenus
import Papers.WP.Proof.Geometry.ActualStandardDiskParameters

/-! The compact core pair homeomorphism restricts to the same specific
canonical circles and to the same specific geometric marked circles. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Topology

namespace WP.Topology.FiniteCircleComponents

private theorem sigma_fiber_iff {I : Type} {X : I → Type} (i : I) (x : Σ j, X j) :
    x ∈ range (@Sigma.mk I X i) ↔ x.1 = i := by
  constructor
  · rintro ⟨u,rfl⟩
    rfl
  · rcases x with ⟨j,u⟩
    intro h
    change j = i at h
    subst j
    exact mem_range_self u

/-- A homeomorphism of disjoint connected families bijects the actual
indices and is a homeomorphism on each original fiber. -/
theorem sigma_homeomorph_restricts_to_components
    {I J : Type} {X : I → Type} {Y : J → Type}
    [∀ i, TopologicalSpace (X i)] [∀ j, TopologicalSpace (Y j)]
    [∀ i, ConnectedSpace (X i)] [∀ j, ConnectedSpace (Y j)]
    (e : (Σ i, X i) ≃ₜ (Σ j, Y j)) :
    ∃ L : I ≃ J, ∃ E : ∀ i, X i ≃ₜ Y (L i), ∀ i u, e ⟨i,u⟩ = ⟨L i,E i u⟩ := by
  let L := (sigmaComponents I X).symm.trans
    ((homeomorphComponents e).trans (sigmaComponents J Y))
  have hL (i : I) (u : X i) : L i = (e ⟨i,u⟩).1 := by
    change sigmaComponents J Y (homeomorphComponents e ((sigmaComponents I X).symm i)) = _
    have he : (sigmaComponents I X).symm i = ConnectedComponents.mk ⟨i,u⟩ := by
      apply (sigmaComponents I X).injective
      rw [(sigmaComponents I X).apply_symm_apply,sigmaComponents_mk]
    rw [he]
    change sigmaComponents J Y (ConnectedComponents.mk (e ⟨i,u⟩)) = _
    exact sigmaComponents_mk J Y (e ⟨i,u⟩).1 (e ⟨i,u⟩).2
  have hEq (i : I) : e '' range (@Sigma.mk I X i) = range (@Sigma.mk J Y (L i)) := by
    apply Subset.antisymm
    · rintro _ ⟨_,⟨u,rfl⟩,rfl⟩
      exact (sigma_fiber_iff _ _).mpr (hL i u).symm
    · rintro _ ⟨v,rfl⟩
      obtain ⟨⟨i',u⟩,hu⟩ := e.surjective ⟨L i,v⟩
      have he : i' = i := L.injective ((hL i' u).trans (congrArg Sigma.fst hu))
      subst i'
      exact ⟨⟨i,u⟩,mem_range_self u,hu⟩
  let A (i) := (IsEmbedding.sigmaMk : IsEmbedding (@Sigma.mk I X i)).toHomeomorph
  let B (j) := (IsEmbedding.sigmaMk : IsEmbedding (@Sigma.mk J Y j)).toHomeomorph
  let E (i : I) := ((A i).trans ((e.image _).trans (Homeomorph.setCongr (hEq i)))).trans
    (B (L i)).symm
  refine ⟨L,E,fun i u => ?_⟩
  have h := (B (L i)).apply_symm_apply
    (((A i).trans ((e.image _).trans (Homeomorph.setCongr (hEq i)))) u)
  exact (congrArg Subtype.val h).symm

end WP.Topology.FiniteCircleComponents

namespace WP.Topology.CanonicalOrientableBoundary

open WP.Topology.CyclicArcCircle
open LeanEval.Topology.ClassificationOfSurfaces

/-- The canonical boundary circle uses the actual free-side parameter. -/
theorem freeCircleHomeomorph_period_parameter (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b)
    (j : Fin b) (t : unitInterval) :
    (freeCircleHomeomorph p b hvalid j (t.val : AddCircle (1 : ℝ))).val = freeArc p b j t := by
  let : T2Space (Quot (OrientableRel p b)) := orientable_quotient_t2 p b hvalid
  let i : Fin (Fintype.card (Fin 1)) := Fin.cast (Fintype.card_fin 1).symm 0
  have hi : WP.Topology.FiniteCyclicInterval.segmentMap (Fintype.card (Fin 1)) (i,t) =
      (t.val : AddCircle (1 : ℝ)) := by
    simp [WP.Topology.FiniteCyclicInterval.segmentMap,i]
  rw [←hi]
  have hSub {A B : Set (Quot (OrientableRel p b))} (h : A = B) (x : A) :
      ((Homeomorph.setCongr h x : B) : Quot (OrientableRel p b)) = x.val := by
    subst B
    rfl
  unfold freeCircleHomeomorph
  simp only [Homeomorph.trans_apply,hSub]
  rw [circleArcHomeomorph_segment_value]

end WP.Topology.CanonicalOrientableBoundary

open scoped UpperHalfPlane MatrixGroups

namespace WP.Geometry.HyperbolicModel.FiniteCut.PhysicalCuspLabels

open WP.Topology WP.Topology.FiniteCircleComponents WP.Topology.CanonicalOrientableBoundary
open ConvexDomain PrimitiveAxisBridge
open LeanEval.Topology.ClassificationOfSurfaces

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ))
variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
variable (z : ℍ) (hz : z ∈ cutOpen Δ F)
variable (hf : OrbitSurface.area Δ univ ≠ ⊤)

local notation "Ke" => finiteCutCompactCore Δ F z hz
local notation "Bfree" => markedCoreBoundary Δ F hs hd z hz hf
local notation "J" => markedIndex Δ F z
local notation "r" => markedPeriod Δ F hs hd z hz
local notation "m" => markedCircleMap Δ F hs hd z hz hf

/-- Under the actual boundary-preserving compact-core pair, the standard
free circles biject with the literal cusp and physical axis circles.
On each individual circle the correspondence is a homeomorphism. -/
theorem actual_marked_circles_transport_along_pair {p b : ℕ}
    (U : StandardOrientable.PairModel Ke Bfree p b) (hvalid : 1 ≤ p ∨ 1 ≤ b) :
    ∃ L : Fin b ≃ J, ∃ E : ∀ j : Fin b, AddCircle (1 : ℝ) ≃ₜ AddCircle (r (L j)),
      ∀ j u, StandardOrientable.orientableModelHomeomorph p b hvalid
          (U.homeomorph (m ⟨L j,E j u⟩)) = (freeCircleHomeomorph p b hvalid j u).val := by
  let S := StandardOrientable.orientableModelHomeomorph p b hvalid
  let B := U.boundaryHomeomorph.trans
    (S.subtype (StandardOrientable.orientableModel_boundary p b hvalid))
  let C := markedCircleHomeomorph Δ F hs hd z hz hf
  let T := freeSideHomeomorph p b hvalid
  let e := T.trans (B.symm.trans C.symm)
  obtain ⟨L,E,hE⟩ := sigma_homeomorph_restricts_to_components e
  refine ⟨L,E,fun j u => ?_⟩
  have h := congrArg (fun x => (B (C x)).val) (hE j u)
  change (B (C (C.symm (B.symm (T ⟨j,u⟩))))).val =
    S (U.homeomorph (m ⟨L j,E j u⟩)) at h
  rw [C.apply_symm_apply,B.apply_symm_apply] at h
  exact h.symm

end WP.Geometry.HyperbolicModel.FiniteCut.PhysicalCuspLabels
