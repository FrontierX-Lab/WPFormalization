import Papers.WP.Proof.AlgebraicGeometry.ActualBranchProjectionSeparating

/-! A finite étale cover off a labelled boundary separating marks and all singular points. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover

open TopologicalSpace IsLocalRing
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.GroundSections StableBranchCover

variable {K : Type} [Field K] {X : Scheme.{0}} {g n : ℕ}
local notation "L" => projectiveLine K
local notation "π" => lineStructureMorphism K
local notation "k" => Spec (CommRingCat.of K)

variable [IsAlgClosed K] [CharZero K]

set_option maxHeartbeats 1700000 in
-- Choose the cover and label the prescribed branch set on the original stable source.
theorem labelled_cover (F : StableMarkedCurveFamily k g n) :
    let q := F.prestable.projection
    letI := F.prestable.lfp
    ∃ (f : F.prestable.curve ⟶ L) (B : Boundary K) (a : Fin n ↪ Fin B.size),
      f ≫ π = q ∧ IsFinite f ∧ Flat f ∧ Surjective f ∧
      Etale (f ∣_ B.complement) ∧ f ⁻¹ᵁ B.complement ≤ q.smoothLocus ∧
      Set.InjOn f ((q.smoothLocus : Set F.prestable.curve)ᶜ ∪
        Set.range (fun i => F.prestable.marks i (closedPoint K))) ∧
      ∀ i, F.prestable.marks i ≫ f = B.marks (a i) := by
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
  let : IsProper q := F.prestable.proper
  let : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian q
  let : CompactSpace ↥Y := QuasiCompact.compactSpace_of_compactSpace q
  let : IsNoetherian Y := ⟨⟩
  let : IsProper π := WP.Geometry.ProjectiveLineRigidity.lineStructure_proper K
  let : IsLocallyNoetherian L := LocallyOfFiniteType.isLocallyNoetherian π
  let Q := BoundedPole.field_fibre F
  let Z := (q.smoothLocus : Set Y)ᶜ ∪ Set.range a
  have hZ : Z.Finite := (actualNodalCurve_nonSmooth_finite q Q.nodal).union (Set.finite_range _)
  have hz (y) (hy : y ∈ Z) : IsClosed ({y} : Set Y) := by
    rcases hy with hn | h
    · exact actualNodalCurve_nonSmooth_point_closed q Q.nodal y hn
    · exact ha _ h
  obtain ⟨f, hf, hfin, hfl, hinj⟩ := separating_pencil q Q Z hZ hz
  let : LocallyOfFinitePresentation f :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  obtain ⟨U, hU, he⟩ := generic_etale f (linePolynomialChart K false)
  have hc (y) (hy : y ∈ f '' Z) : IsClosed ({y} : Set L) := by
    obtain ⟨z, h, rfl⟩ := hy
    rw [← Set.image_singleton]
    exact f.isClosedMap _ (hz _ h)
  obtain ⟨B, hB, havoid⟩ := finite_boundary U hU (f '' Z) (hZ.image f) hc
  have ha' (i) : a i ∈ Z := Or.inr (Set.mem_range_self i)
  have hm (i) : ∃ b, F.prestable.marks i ≫ f = B.marks b :=
    label B _ (by rw [Category.assoc, hf]; exact F.prestable.section_eq _)
      (havoid _ ⟨a i, ha' i, rfl⟩)
  choose b hb using hm
  have hi : Function.Injective b := by
    intro i j hij
    have hh : F.prestable.marks i ≫ f = F.prestable.marks j ≫ f := by rw [hb, hb, hij]
    have hh' : a i = a j := hinj (ha' i) (ha' j)
      (congrArg (fun e : k ⟶ L => e (closedPoint K)) hh)
    by_contra hne
    exact Set.disjoint_left.mp (F.prestable.disjoint hne) (Set.mem_range_self (closedPoint K))
      ⟨closedPoint K, hh'.symm⟩
  refine ⟨f, B, ⟨b, hi⟩, hf, hfin, hfl, StableBranchCover.onto f, he _ hB, ?_, hinj, hb⟩
  exact fun y hy => not_not.mp (fun hn => havoid _ ⟨y, Or.inl hn, rfl⟩ hy)


end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
