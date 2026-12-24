import Papers.WP.Proof.AlgebraicGeometry.ActualPencilOrderedDimension

/-! One independent relative coordinate for each smooth ordered marking. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.AtlasDimension

local notation "K" => Spec (CommRingCat.of ℂ)

variable {T S R V W U A : Scheme.{0}} {g n : ℕ} {q : T ⟶ K} {p : S ⟶ K} {r : R ⟶ K}
    {G : StableMarkedCurveFamily T g n} {F : StableMarkedCurveFamily S g n}
    {H : StableMarkedCurveFamily R g n}

open StableMarkedFamilyOver TopologicalSpace

open PencilSlice NodalFreshMark


open PencilGrad
local notation "o" => IsLocalRing.closedPoint ℂ

namespace AtDim

theorem lift (j : T ⟶ S) [IsOpenImmersion j] (u : K ⟶ S) (z : T) (hz : j z = u o) :
    ∃ v : K ⟶ T, v ≫ j = u := by
  have hf : Set.range u ⊆ Set.range j := by
    rintro _ ⟨x, rfl⟩
    rw [Subsingleton.elim x o]
    exact ⟨z, hz⟩
  exact ⟨IsOpenImmersion.lift j u hf, IsOpenImmersion.lift_fac _ _ _⟩

theorem of_mark {B : Type} [CommRing B]
    (f : S ⟶ Spec (CommRingCat.of B)) [Flat f] [LocallyOfFinitePresentation f]
    (b : K ⟶ Spec (CommRingCat.of B)) (a : Spec (CommRingCat.of B) ⟶ K) (hb : b ≫ a = 𝟙 _)
    (D : StableMarkedCurveFamily K g n) {v : D.prestable.curve ⟶ S}
    (hv : IsPullback v D.prestable.projection f b) (i : Fin n) :
    AtDim f (D.prestable.marks i ≫ v) 1 := by
  let e := hv.flip.isoPullback
  let z := e.hom (D.prestable.marks i o)
  have hs : SmoothAt (pullback.fst b f) z :=
    smoothAt_transport e _ hv.flip.isoPullback_hom_fst (actualStableMark_smoothAt_overField D i o)
  have hx : pullback.snd b f z = (D.prestable.marks i ≫ v) o := by
    rw [Scheme.Hom.comp_apply, ← hv.flip.isoPullback_hom_snd, Scheme.Hom.comp_apply]
  have hw := smooth_at_rational_fibre f a hb z hs
  rw [hx] at hw
  obtain ⟨A, j, t, ht, hj, h₁⟩ :=
    actualSmoothRelativeDimensionOne_neighbourhood_of_fibre f b _ z hx hw hs
  obtain ⟨w, hw'⟩ := lift j _ t ht
  exact ⟨Spec A, j, w, hw', hj, h₁⟩

theorem baseTable_dimension (hr : 2 < 2 * g + n) (m : ℕ)
    (u : K ⟶ (models hr m).base) (hu : u ≫ (models hr m).ground = 𝟙 K) :
    AtDim (baseTable hr m) u n := by
  let F := (models hr m).family
  let D := cartesianStableFamily F u
  have h₁ : AtDim (PencilGrad.ordered m g n).down (u ≫ inclusion hr m) n := by
    apply ordered
    intro i
    have hc := (IsPullback.of_hasPullback F.prestable.projection u).paste_horiz
      (table_square hr m)
    have hb : (u ≫ baseTable hr m) ≫ Spec.algebraMap ℂ (param m g) = 𝟙 _ := by
      rw [Category.assoc, ← table_ground, hu]
    have hd := of_mark (family m g) _ _ hb D hc i
    have he : D.prestable.marks i ≫ pullback.fst F.prestable.projection u =
        u ≫ F.prestable.marks i := cartesianMarks_fst _ _ _ F.prestable.section_eq _
    rw [← Category.assoc, he, Category.assoc, table_marks, ← Category.assoc] at hd
    exact hd
  have hd := (etale (inclusion hr m) u).comp h₁
  rw [zero_add] at hd
  exact hd

end AtDim


end WP.AlgebraicGeometry.MarkedCurves.AtlasDimension
