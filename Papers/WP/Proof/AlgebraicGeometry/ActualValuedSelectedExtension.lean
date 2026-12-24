import Papers.WP.Proof.AlgebraicGeometry.ActualValuedRegularMarks

/-! Extending retained and omitted markings on a fixed proper model. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal

variable {V L : Type} [CommRing V] [IsDomain V] [ValuationRing V]
    [Field L] [Algebra V L] [IsFractionRing V L] {g n m : ℕ}

local notation "k" => Spec (CommRingCat.of L)
local notation "S" => Spec (CommRingCat.of V)
local notation "η" => Spec.algebraMap V L

variable (i : Fin m ↪ Fin n) (F : StableMarkedCurveFamily (Spec (CommRingCat.of L)) g n)
    (E : StableMarkedCurveFamily (Spec (CommRingCat.of V)) g m)

omit [IsFractionRing V L] in
/-- The extended sections recover the original pointed generic fibre when
their closed values are still distinct and smooth. -/
theorem regular_extension (h : SelectedChart.StaysStable i F)
    (w : actualStableSelectedMarks i F h ⟶ cartesianStableFamily E η)
    (s : Fin n → (S ⟶ E.prestable.curve)) (hs : ∀ t, s t ≫ E.prestable.projection = 𝟙 _)
    (he : ∀ t, η ≫ s t = F.prestable.marks t ≫ w.iso.hom ≫ pullback.fst E.prestable.projection η)
    (hi : ∀ u, s (i u) = E.prestable.marks u) (hr : regular_sections E s) :
    ∃ D : StableMarkedCurveFamily S g n, Nonempty (F ⟶ cartesianStableFamily D η) := by
  let D := extend_stable E s hs hr i hi
  let p := E.prestable.projection
  have hw : w.iso.hom ≫ pullback.snd p η = F.prestable.projection := w.hom_over
  refine ⟨D,⟨⟨w.iso,hw,?_⟩⟩⟩
  intro t
  apply pullback.hom_ext
  · rw [Category.assoc]
    exact (he t).symm.trans (cartesianMarks_fst p η s hs t).symm
  change (F.prestable.marks t ≫ w.iso.hom) ≫ pullback.snd p η =
    cartesianMarks p η s hs t ≫ pullback.snd p η
  rw [Category.assoc,hw,F.prestable.section_eq]
  exact (cartesianMarks_snd p η s hs t).symm

/-- An obstruction on the special fibre involves an omitted label,
either in a collision or at a nonsmooth point of the curve. -/
def obstruction (s : Fin n → (S ⟶ E.prestable.curve)) : Prop :=
  letI := E.prestable.lfp
  ∃ t, t ∉ Set.range i ∧ (s t (IsLocalRing.closedPoint V) ∉ E.prestable.projection.smoothLocus ∨
    ∃ u, u ≠ t ∧ s u (IsLocalRing.closedPoint V) = s t (IsLocalRing.closedPoint V))

theorem regular_or_obstruction (s : Fin n → (S ⟶ E.prestable.curve))
    (hi : ∀ u, s (i u) = E.prestable.marks u) :
    regular_sections E s ∨ obstruction i E s := by
  let := E.prestable.lfp
  let x := IsLocalRing.closedPoint V
  by_cases ho : obstruction i E s
  · exact Or.inr ho
  left
  constructor
  · intro a b he
    by_contra hne
    by_cases hA : a ∈ Set.range i
    · by_cases hB : b ∈ Set.range i
      · obtain ⟨u,rfl⟩ := hA
        obtain ⟨v,rfl⟩ := hB
        have he' : E.prestable.marks u x = E.prestable.marks v x := by
          rw [← hi, ← hi]
          exact he
        exact Set.disjoint_left.mp (E.prestable.disjoint (fun h => hne (congrArg i h)))
          ⟨x,he'⟩ (Set.mem_range_self x)
      exact ho ⟨b,hB,Or.inr ⟨a,hne,he⟩⟩
    exact ho ⟨a,hA,Or.inr ⟨b,Ne.symm hne,he.symm⟩⟩
  intro t
  by_cases hA : t ∈ Set.range i
  · obtain ⟨u,rfl⟩ := hA
    let N := E.prestable.smoothMarks u
    let := N.open_j
    let := N.smooth
    rw [hi, ← N.factor, Scheme.Hom.comp_apply]
    change N.sectionLift x ∈ N.j ⁻¹ᵁ E.prestable.projection.smoothLocus
    rw [Scheme.Hom.preimage_smoothLocus_eq, Scheme.Hom.smoothLocus_eq_top]
    exact trivial
  exact by_contra fun h => ho ⟨t,hA,Or.inl h⟩

/-- After retaining any stable selection, valuation extension reduces to
resolving new collisions and nonsmooth specializations, on a fixed model. -/
theorem selected_extension_or_obstruction (h : SelectedChart.StaysStable i F)
    (hE : Extension g m V L) :
    (∃ D : StableMarkedCurveFamily S g n, Nonempty (F ⟶ cartesianStableFamily D η)) ∨
    ∃ (B : StableMarkedCurveFamily S g m)
      (w : actualStableSelectedMarks i F h ⟶ cartesianStableFamily B η)
      (s : Fin n → (S ⟶ B.prestable.curve)),
      (∀ t, s t ≫ B.prestable.projection = 𝟙 _) ∧
      (∀ t, η ≫ s t = F.prestable.marks t ≫ w.iso.hom ≫ pullback.fst B.prestable.projection η) ∧
      (∀ u, s (i u) = B.prestable.marks u) ∧ obstruction i B s := by
  obtain ⟨B,⟨w⟩⟩ := hE (actualStableSelectedMarks i F h)
  obtain ⟨s,hs,he,hi⟩ := retained_sections i F B h w
  rcases regular_or_obstruction i B s hi with hr | ho
  · exact Or.inl (regular_extension i F B h w s hs he hi hr)
  exact Or.inr ⟨B,w,s,hs,he,hi,ho⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal
