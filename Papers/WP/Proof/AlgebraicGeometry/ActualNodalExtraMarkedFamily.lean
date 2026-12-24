import Papers.WP.Proof.AlgebraicGeometry.ActualNodalMarkedSmoothReflection

/-! The universal extra smooth point on a possibly nodal marked family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

namespace NodalFreshMark

variable {S : Scheme.{0}} {g n : ℕ} (F : StableMarkedCurveFamily S g n)

local notation "X" => F.prestable.curve
local notation "p" => F.prestable.projection
local notation "s" => F.prestable.marks

/-- The relative smooth open, excluding every existing marked section. -/
def parameterOpen : (X).Opens := by
  let : LocallyOfFinitePresentation p := F.prestable.lfp
  exact (F.prestable.projection.smoothLocus) ⊓ FreshMark.parameterOpen F

/-- The scheme of choices of one additional point. -/
abbrev parameter := (parameterOpen F).toScheme

/-- Its tautological map to the original curve. -/
abbrev point : parameter F ⟶ X := (parameterOpen F).ι

/-- Its structure map to the shorter configuration. -/
abbrev base : parameter F ⟶ S := point F ≫ p

theorem point_avoids (x : parameter F) (i : Fin n) : point F x ∉ Set.range (s i) := by
  apply (FreshMark.mem_point_range F (point F x)).mp _ i
  rw [FreshMark.point, Scheme.Opens.range_ι]
  exact x.property.2

private def appended (a : S ⟶ X) : Fin (n + 1) → (S ⟶ X) :=
  Fin.snoc (α := fun _ => S ⟶ X) s a

private def extendPrestable (a : S ⟶ X) (ha : a ≫ p = 𝟙 S)
    (hd : ∀ i, Disjoint (Set.range a) (Set.range (s i))) (N : SmoothSectionNeighbourhood p a) :
    PointedPrestableFamily S g (n + 1) where
  curve := X
  projection := p
  proper := F.prestable.proper
  flat := F.prestable.flat
  lfp := F.prestable.lfp
  connected := F.prestable.connected
  reduced := F.prestable.reduced
  geometricFibres := F.prestable.geometricFibres
  marks := appended F a
  section_eq := by
    refine Fin.lastCases ?_ (fun i => ?_)
    · rw [appended, Fin.snoc_last, ha]
    · rw [appended, Fin.snoc_castSucc, F.prestable.section_eq]
  disjoint := by
    intro i j hij
    cases i using Fin.lastCases <;> cases j using Fin.lastCases
    · exact (hij rfl).elim
    · rw [appended, Fin.snoc_last, Fin.snoc_castSucc]
      exact hd _
    · rw [appended, Fin.snoc_castSucc, Fin.snoc_last]
      exact (hd _).symm
    · rw [appended, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact F.prestable.disjoint (fun h => hij (congrArg Fin.castSucc h))
  smoothMarks := by
    refine Fin.lastCases ?_ (fun i => ?_)
    · rw [appended, Fin.snoc_last]
      exact N
    · rw [appended, Fin.snoc_castSucc]
      exact F.prestable.smoothMarks i

private def extendStable (a : S ⟶ X) (ha : a ≫ p = 𝟙 S)
    (hd : ∀ i, Disjoint (Set.range a) (Set.range (s i))) (N : SmoothSectionNeighbourhood p a) :
    StableMarkedCurveFamily S g (n + 1) where
  prestable := extendPrestable F a ha hd N
  stable := by
    intro K hK hAlg y
    let q := pullback.snd p y
    let u := fibreMarks F.prestable y
    let v := fibreMarks (extendPrestable F a ha hd N) y
    have he (i : Fin n) : v i.castSucc = u i := by
      apply pullback.hom_ext
      · change cartesianMarks p y (appended F a) (extendPrestable F a ha hd N).section_eq
          i.castSucc ≫ pullback.fst p y =
            cartesianMarks p y s F.prestable.section_eq i ≫ pullback.fst p y
        rw [cartesianMarks_fst, cartesianMarks_fst, appended, Fin.snoc_castSucc]
      · exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm
    let r : MarkedFamilyIso q q v v → MarkedFamilyIso q q u u := fun b =>
      ⟨b.iso, b.hom_over, fun i => by rw [← he i]; exact b.marks _⟩
    let : Finite (MarkedFamilyIso q q u u) := F.stable K y
    exact Finite.of_injective r (fun _ _ h => MarkedFamilyIso.ext_iso (congrArg
      (fun z : MarkedFamilyIso q q u u => z.iso) h))

local notation "t" => base F

/-- The tautological section of the base change of the old curve. -/
def diagonal : parameter F ⟶ pullback p t :=
  pullback.lift (point F) (𝟙 _) (Category.id_comp _).symm

theorem diagonal_fst : diagonal F ≫ pullback.fst p t = point F := pullback.lift_fst _ _ _

theorem diagonal_snd : diagonal F ≫ pullback.snd p t = 𝟙 _ := pullback.lift_snd _ _ _

private theorem disjoint (i : Fin n) : Disjoint (Set.range (diagonal F))
    (Set.range ((cartesianStableFamily F t).prestable.marks i)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨x, rfl⟩ ⟨y, h⟩
  let a := pullback.fst p t
  have he : a (diagonal F x) = point F x :=
    congrArg (fun z : parameter F ⟶ X => z x) (diagonal_fst F)
  have hi : a ((cartesianStableFamily F t).prestable.marks i y) = s i (t y) :=
    congrArg (fun z : parameter F ⟶ X => z y) (cartesianMarks_fst p t s
      F.prestable.section_eq i)
  exact point_avoids F x i
    ⟨t y, hi.symm.trans ((congrArg a h).trans he)⟩

/-- The open of smooth points on the old curve pulls back to a smooth neighbourhood
of the diagonal section, even when the family also has singular points. -/
def diagonalSmooth : SmoothSectionNeighbourhood (pullback.snd p t) (diagonal F) := by
  let : LocallyOfFinitePresentation p := F.prestable.lfp
  let U := F.prestable.projection.smoothLocus
  have h : Set.range (point F) ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι U]
    rintro _ ⟨x, rfl⟩
    exact x.property.1
  let j := pullback.fst (pullback.fst p t) U.ι
  let a := IsOpenImmersion.lift U.ι (point F) h
  let b := pullback.lift (diagonal F) a ((diagonal_fst F).trans
    (IsOpenImmersion.lift_fac U.ι (point F) h).symm)
  have hc := (IsPullback.of_hasPullback (pullback.fst p t) U.ι).flip.paste_vert
    (IsPullback.of_hasPullback p t)
  exact {
    U := _
    j := j
    open_j := inferInstance
    sectionLift := b
    factor := pullback.lift_fst _ _ _
    smooth := MorphismProperty.of_isPullback hc (smoothLocus_openRestriction_smooth p) }

/-- The family carrying one more ordered smooth mark. -/
def family : StableMarkedCurveFamily (parameter F) g (n + 1) :=
  extendStable (cartesianStableFamily F t) (diagonal F) (diagonal_snd F)
    (disjoint F) (diagonalSmooth F)

theorem family_irreducible (hF : ActualMarkedIrreducibleFibres F) :
    ActualMarkedIrreducibleFibres (family F) := by
  intro K hK hAlg y
  let e := iteratedPullbackIso p t y
  let : IrreducibleSpace ↥(pullback p (y ≫ t)) := hF K (y ≫ t)
  exact Function.Surjective.irreducibleSpace e.inv.continuous e.inv.homeomorph.surjective

theorem old_mark (i : Fin n) : (family F).prestable.marks i.castSucc ≫ pullback.fst p t =
    t ≫ s i := by
  change appended (cartesianStableFamily F t) (diagonal F) i.castSucc ≫ _ = _
  rw [appended, Fin.snoc_castSucc]
  exact cartesianMarks_fst p t s F.prestable.section_eq i

theorem new_mark : (family F).prestable.marks (Fin.last n) ≫ pullback.fst p t = point F := by
  change appended (cartesianStableFamily F t) (diagonal F) (Fin.last n) ≫ _ = _
  rw [appended, Fin.snoc_last, diagonal_fst]

end NodalFreshMark

end WP.AlgebraicGeometry.MarkedCurves
