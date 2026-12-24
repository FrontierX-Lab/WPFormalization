import Papers.WP.Proof.AlgebraicGeometry.ActualValuedRetainedSections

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

variable {X : Scheme.{0}}

/-- A section through the smooth locus at the closed point factors through
that same smooth open globally. -/
def smooth_over_local (p : X ⟶ S) [LocallyOfFinitePresentation p]
    (a : S ⟶ X) (ha : a (IsLocalRing.closedPoint V) ∈ p.smoothLocus) :
    SmoothSectionNeighbourhood p a := by
  let U := p.smoothLocus
  have hr : Set.range a ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x,rfl⟩
    exact ((IsLocalRing.specializes_closedPoint x).map a.continuous).mem_open U.isOpen ha
  exact {
    U := _
    j := U.ι
    open_j := inferInstance
    sectionLift := IsOpenImmersion.lift U.ι a hr
    factor := IsOpenImmersion.lift_fac _ _ _
    smooth := smoothLocus_openRestriction_smooth p }

/-- Distinct specializations of sections imply disjointness on the whole base. -/
theorem disjoint_over_local (p : X ⟶ S) [IsSeparated p]
    (a b : S ⟶ X) (ha : a ≫ p = 𝟙 _) (hb : b ≫ p = 𝟙 _)
    (hne : a (IsLocalRing.closedPoint V) ≠ b (IsLocalRing.closedPoint V)) :
    Disjoint (Set.range a) (Set.range b) := by
  let : IsClosedImmersion (b ≫ p) := by rw [hb]; infer_instance
  let : IsClosedImmersion b := IsClosedImmersion.of_comp _ p
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,rfl⟩ h
  obtain ⟨y,hy⟩ := ((IsLocalRing.specializes_closedPoint x).map a.continuous).mem_closed
    b.isClosedEmbedding.isClosed_range h
  have he : y = IsLocalRing.closedPoint V := by
    have h' := congrArg p hy
    rwa [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hb, ha] at h'
  exact hne (hy.symm.trans (congrArg b he))

variable (E : StableMarkedCurveFamily (Spec (CommRingCat.of V)) g m)
    (s : Fin n → (Spec (CommRingCat.of V) ⟶ E.prestable.curve))

/-- The two conditions for the new sections checked on the original model. -/
def regular_sections : Prop :=
  letI := E.prestable.lfp
  Function.Injective (fun t => s t (IsLocalRing.closedPoint V)) ∧
    ∀ t, s t (IsLocalRing.closedPoint V) ∈ E.prestable.projection.smoothLocus

/-- Add any collection of sections on the original curve, in a prescribed order. -/
def extend_prestable (hs : ∀ t, s t ≫ E.prestable.projection = 𝟙 _)
    (h : regular_sections E s) : PointedPrestableFamily S g n where
  curve := E.prestable.curve
  projection := E.prestable.projection
  proper := E.prestable.proper
  flat := E.prestable.flat
  lfp := E.prestable.lfp
  connected := E.prestable.connected
  reduced := E.prestable.reduced
  geometricFibres := E.prestable.geometricFibres
  marks := s
  section_eq := hs
  disjoint := by
    let := E.prestable.proper
    intro a b hab
    exact disjoint_over_local _ _ _ (hs a) (hs b) (fun he => hab (h.1 he))
  smoothMarks := by
    let := E.prestable.lfp
    exact fun t => smooth_over_local _ (s t) (h.2 t)

/-- Extra labels can only cut down the automorphism group on each geometric
fibre. No assumption on the smoothness of the whole curve is needed. -/
def extend_stable (hs : ∀ t, s t ≫ E.prestable.projection = 𝟙 _)
    (h : regular_sections E s) (i : Fin m ↪ Fin n) (hi : ∀ u, s (i u) = E.prestable.marks u) :
    StableMarkedCurveFamily S g n where
  prestable := extend_prestable E s hs h
  stable := by
    intro K _ _ y
    let p := E.prestable.projection
    let q := pullback.snd p y
    let u := fibreMarks E.prestable y
    let v := fibreMarks (extend_prestable E s hs h) y
    have he (j : Fin m) : v (i j) = u j := by
      apply pullback.hom_ext
      · change cartesianMarks p y s hs (i j) ≫ pullback.fst p y =
          cartesianMarks p y E.prestable.marks E.prestable.section_eq j ≫ pullback.fst p y
        rw [cartesianMarks_fst, cartesianMarks_fst, hi]
      exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm
    let r : MarkedFamilyIso q q v v → MarkedFamilyIso q q u u := fun b =>
      ⟨b.iso, b.hom_over, fun j => by rw [← he j]; exact b.marks _⟩
    let : Finite (MarkedFamilyIso q q u u) := E.stable K y
    exact Finite.of_injective r (fun _ _ hb => MarkedFamilyIso.ext_iso (congrArg
      (fun z : MarkedFamilyIso q q u u => z.iso) hb))

end WP.AlgebraicGeometry.MarkedCurves.StableReal
