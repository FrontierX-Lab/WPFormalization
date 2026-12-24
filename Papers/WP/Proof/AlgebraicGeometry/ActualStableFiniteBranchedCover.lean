import Papers.WP.Proof.AlgebraicGeometry.ActualProjectiveLineFiniteBoundary
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteFlatGenericEtale
import Papers.WP.Proof.AlgebraicGeometry.ActualStableFibreComponentCount
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalSingularLocusFinite

/-! A finite surjective cover of a labelled projective line from every stable geometric fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

namespace WP.AlgebraicGeometry.MarkedCurves.StableBranchCover

open TopologicalSpace
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.ProjectiveLineSpecialPoints WP.Geometry.Prestable
open WP.AlgebraicGeometry.CurveGenus

variable {K : Type} [Field K]

local notation "L" => projectiveLine K
local notation "π" => lineStructureMorphism K
local notation "k" => Spec (CommRingCat.of K)

variable {X : Scheme.{0}} {g n : ℕ}

/-- A finite flat projection of a nonempty curve onto the integral projective line is onto. -/
theorem onto [Nonempty X] (f : X ⟶ L) [IsFinite f] [Flat f] : Surjective f := by
  let : IsIntegral L := WP.Geometry.ProjectiveLineGeometry.projectiveLine_integral K
  let : IsProper π := WP.Geometry.ProjectiveLineRigidity.lineStructure_proper K
  let : IsLocallyNoetherian L := LocallyOfFiniteType.isLocallyNoetherian π
  let : LocallyOfFinitePresentation f :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have h : IsClopen (Set.range f) := ⟨f.isClosedMap.isClosed_range, f.isOpenMap.isOpen_range⟩
  exact ⟨Set.range_eq_univ.mp (h.eq_univ (Set.range_nonempty f))⟩

variable [IsAlgClosed K] [CharZero K]

set_option maxHeartbeats 1300000 in
-- Keep the branch values, the prescribed closed set, and all original singular values.
/-- A finite projection admitting only étale smooth points away from a labelled
boundary. The boundary contains the images of any prescribed finite set of
closed source points and an additional finite set of closed target values. -/
theorem finite_cover [Nonempty X] [IsReduced X] (q : X ⟶ k)
    [LocallyOfFinitePresentation q] (F : PrestableFieldFibre q g)
    (S : Set X) (hS : S.Finite) (hs : ∀ x ∈ S, IsClosed ({x} : Set X))
    (T : Set L) (hT : T.Finite) (ht : ∀ x ∈ T, IsClosed ({x} : Set L)) :
    ∃ (f : X ⟶ L) (B : Boundary K), f ≫ π = q ∧ IsFinite f ∧ Flat f ∧ Surjective f ∧
      (∀ V ≤ B.complement, Etale (f ∣_ V)) ∧ f ⁻¹ᵁ B.complement ≤ q.smoothLocus ∧
      (∀ x ∈ S, f x ∉ B.complement) ∧ ∀ y ∈ T, y ∉ B.complement := by
  let : IsProper q := F.proper
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian q
  let : CompactSpace ↥X := QuasiCompact.compactSpace_of_compactSpace q
  let : IsNoetherian X := ⟨⟩
  let : IsProper π := WP.Geometry.ProjectiveLineRigidity.lineStructure_proper K
  let : IsLocallyNoetherian L := LocallyOfFiniteType.isLocallyNoetherian π
  obtain ⟨f,hf,hFin,hFlat⟩ := exists_actualNodalCurve_finiteFlatProjectiveLineMap q F
  let : LocallyOfFinitePresentation f :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  obtain ⟨U,hU,he⟩ := generic_etale f (linePolynomialChart K false)
  let Z := (q.smoothLocus : Set X)ᶜ ∪ S
  have hZ : Z.Finite := (actualNodalCurve_nonSmooth_finite q F.nodal).union hS
  have hz (x) (hx : x ∈ Z) : IsClosed ({x} : Set X) := by
    rcases hx with hn | h
    · exact actualNodalCurve_nonSmooth_point_closed q F.nodal x hn
    · exact hs x h
  have hc (y) (hy : y ∈ f '' Z ∪ T) : IsClosed ({y} : Set L) := by
    rcases hy with ⟨x,hx,rfl⟩ | h
    · rw [← Set.image_singleton]
      exact f.isClosedMap _ (hz _ hx)
    · exact ht y h
  obtain ⟨B,hB,havoid⟩ := finite_boundary U hU (f '' Z ∪ T) ((hZ.image f).union hT) hc
  have ha (x) (hx : x ∈ Z) : f x ∉ B.complement := havoid _ (Or.inl ⟨x,hx,rfl⟩)
  refine ⟨f,B,hf,hFin,hFlat,onto f,fun V hV => he V (hV.trans hB),?_,
    fun x h => ha x (Or.inr h), fun y h => havoid y (Or.inr h)⟩
  exact fun x h => not_not.mp (fun hn => ha x (Or.inl hn) h)

/-- On every geometric stable curve the ordered markings and all nodes project
into the exceptional boundary. The remaining projection is finite étale and onto. -/
theorem stable_cover (F : StableMarkedCurveFamily k g n) :
    let q := F.prestable.projection
    letI := F.prestable.lfp
    ∃ (f : F.prestable.curve ⟶ L) (B : Boundary K),
      f ≫ π = q ∧ IsFinite f ∧ Flat f ∧ Surjective f ∧
      IsFinite (f ∣_ B.complement) ∧ Etale (f ∣_ B.complement) ∧
      Surjective (f ∣_ B.complement) ∧ f ⁻¹ᵁ B.complement ≤ q.smoothLocus ∧
      ∀ i x, f (F.prestable.marks i x) ∉ B.complement := by
  let q := F.prestable.projection
  let Y := F.prestable.curve
  let : LocallyOfFinitePresentation q := F.prestable.lfp
  let : Flat q := F.prestable.flat
  let : GeometricallyReduced q := F.prestable.reduced
  let : GeometricallyConnected q := F.prestable.connected
  let : IsReduced Y := GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian q
  obtain ⟨x,_⟩ := q.surjective (closedPoint K)
  let : Nonempty Y := ⟨x⟩
  let a := fun i => F.prestable.marks i (closedPoint K)
  have ha : ∀ y ∈ Set.range a, IsClosed ({y} : Set Y) := by
    rintro _ ⟨i,rfl⟩
    let : IsClosedImmersion (F.prestable.marks i) :=
      isClosedImmersion_of_comp_eq_id q _ (F.prestable.section_eq i)
    have he : Set.range (F.prestable.marks i) = {a i} := by
      ext y
      constructor
      · rintro ⟨z,rfl⟩
        exact congrArg (F.prestable.marks i) (Subsingleton.elim z (closedPoint K))
      · rintro rfl
        exact Set.mem_range_self _
    rw [← he]
    exact (F.prestable.marks i).isClosedEmbedding.isClosed_range
  obtain ⟨f,B,hf,hfin,hflat,honto,he,hs,hm,_⟩ := finite_cover q (BoundedPole.field_fibre F)
    (Set.range a) (Set.finite_range _) ha ∅ Set.finite_empty (by simp)
  refine ⟨f,B,hf,hfin,hflat,honto,inferInstance,he _ le_rfl,?_,hs,?_⟩
  · exact MorphismProperty.of_isPullback (P := @Surjective)
      (isPullback_morphismRestrict f B.complement).flip honto
  intro i z
  exact hm _ ⟨i,congrArg (F.prestable.marks i) (Subsingleton.elim _ z)⟩

end WP.AlgebraicGeometry.MarkedCurves.StableBranchCover
