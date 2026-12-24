import Papers.WP.Proof.AlgebraicGeometry.ActualPencilSliceSmooth
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilSliceAtlas
import Papers.WP.Proof.AlgebraicGeometry.ActualStableArtinAtlasCriterion

/-! The only input to obtain smooth charts over ℂ is lifting the actual
marked stable curve through a socle extension. The lift need not be unique. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.PencilSlice

local notation "K" => Spec (CommRingCat.of ℂ)

variable {T S R V W U A : Scheme.{0}} {g n : ℕ} {q : T ⟶ K} {p : S ⟶ K} {r : R ⟶ K}
    {G : StableMarkedCurveFamily T g n} {F : StableMarkedCurveFamily S g n}
    {H : StableMarkedCurveFamily R g n}

open StableMarkedFamilyOver TopologicalSpace

/-- A lift of the original family, with the entire Cartesian square and each
marked section prescribed on the small quotient. -/
def Unobstructed (g n : ℕ) : Prop :=
  ∀ {A : Type} [CommRing A] [IsLocalRing A] [IsArtinianRing A]
    (σ : ℂ →+* A) (ρ : A →+* ℂ), ρ.comp σ = RingHom.id ℂ →
    ∀ x : A, x ≠ 0 → x ∈ IsLocalRing.maximalIdeal A →
      (∀ b ∈ IsLocalRing.maximalIdeal A, b * x = 0) →
      ∀ D : StableMarkedCurveFamily (Spec (CommRingCat.of (A ⧸ Ideal.span {x}))) g n,
        let j := sp (Ideal.Quotient.mk (Ideal.span {x}))
        ∃ (L : StableMarkedCurveFamily (Spec (CommRingCat.of A)) g n)
          (a : D.prestable.curve ⟶ L.prestable.curve),
          IsPullback a D.prestable.projection L.prestable.projection j ∧
          ∀ i, D.prestable.marks i ≫ a = j ≫ L.prestable.marks i

theorem ExistsExtension.of_small (h : SmallExtensionChart p F) : ExistsExtension p F := by
  intro A _ _ _ σ ρ he x hx hm hk D B hb
  obtain ⟨L, hl, hh, _⟩ := h σ ρ he x hx hm hk D B hb
  exact ⟨L, hl, hh⟩

theorem ExistsExtension.smooth (h : ExistsExtension p F) [LocallyOfFiniteType p]
    (hu : Unobstructed g n) : Smooth p := by
  apply PencilSlice.smooth p (𝟙 K)
  intro A _ _ _ σ ρ he x hx hm hk s hs z hz
  rw [Category.comp_id] at hs
  subst s
  let D := cartesianStableFamily F z
  let j := sp (Ideal.Quotient.mk (Ideal.span {x}))
  obtain ⟨L, a, ha, hm'⟩ := hu σ ρ he x hx hm hk D
  let B : MarkedChartSpan (sp σ) p L F (Spec (CommRingCat.of (A ⧸ Ideal.span {x}))) :=
    { curve := D.prestable.curve
      projection := D.prestable.projection
      left := j
      right := z
      comm := hz.symm
      toLeft := a
      toRight := pullback.fst F.prestable.projection z
      leftCart := ha
      rightCart := IsPullback.of_hasPullback _ _
      marks := D.prestable.marks
      section_eq := D.prestable.section_eq
      leftMarks := hm'
      rightMarks := cartesianMarks_fst _ _ _ F.prestable.section_eq }
  obtain ⟨W, hw, ht⟩ := h σ ρ he x hx hm hk L B rfl
  exact ⟨W.right, W.comm.symm.trans (by rw [hw, Category.id_comp]), ht.2.1⟩

theorem smooth_atlas {ι : Type} {Y : ι → Model g n}
    [∀ i, LocallyOfFinitePresentation (Y i).ground] (hu : Unobstructed g n)
    (h : ∀ {B : Scheme.{0}} (b : B ⟶ K) (D : StableMarkedCurveFamily B g n), AtlasAt Y b D)
    (i : ι) : Smooth (Y i).ground :=
  ExistsExtension.smooth (ExistsExtension.of_small (smallExtension_of_atlas h i)) hu

end WP.AlgebraicGeometry.MarkedCurves.PencilSlice
