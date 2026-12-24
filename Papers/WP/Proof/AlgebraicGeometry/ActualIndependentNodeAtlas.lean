import Papers.WP.Proof.AlgebraicGeometry.ActualIndependentNode
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealTransverseTest

/-! Liftability of all rational points is preserved by the same tangent in a chosen atlas. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.SmoothingDensity


open WP.Geometry.Prestable PencilSlice StableMarkedFamilyOver
local notation "K" => Spec (CommRingCat.of ℂ)
local notation "A" => TrivSqZeroExt ℂ ℂ
local notation "D" => Spec (CommRingCat.of (A))
local notation "red" => Spec.map (CommRingCat.ofHom
  (AlgHom.toRingHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ)))
local notation "d₀" => Spec.algebraMap ℂ (TrivSqZeroExt ℂ ℂ)

variable {g n : ℕ} {ι : Type} (Y : ι → StableMarkedFamilyOver K g n) (i : ι)
local notation "B" => (Y i)
local notation "p" => PointedPrestableFamily.projection
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (Y i)))

theorem all_sections_test (s : K ⟶ (B).base) (hs : s ≫ (B).ground = 𝟙 _)
    (L : StableMarkedCurveFamily D g n) (b : pullback p s ⟶ L.prestable.curve)
    (hb : IsPullback b (pullback.snd p s) L.prestable.projection red)
    (hm : ∀ j, (cartesianStableFamily (B).family s).prestable.marks j ≫ b =
      red ≫ L.prestable.marks j)
    (hc : AtlasAt Y d₀ L) :
    ∃ t : D ⟶ (B).base, red ≫ t = s ∧ t ≫ (B).ground = d₀ ∧
      ∀ z : K ⟶ pullback p s, z ≫ pullback.snd p s = 𝟙 _ →
      ((∃ v : D ⟶ (B).family.prestable.curve,
        red ≫ v = z ≫ pullback.fst p s ∧ v ≫ p = t) ↔
        ∃ u : D ⟶ L.prestable.curve, red ≫ u = z ≫ b ∧ u ≫ L.prestable.projection = 𝟙 _) := by
  have h₀ : red ≫ d₀ = 𝟙 _ := by
    rw [Spec.algebraMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact Spec.map_id _
  let E : MarkedChartSpan d₀ (B).ground L (B).family K := {
    curve := pullback p s
    projection := pullback.snd p s
    left := red
    right := s
    comm := h₀.trans hs.symm
    toLeft := b
    toRight := pullback.fst p s
    leftCart := hb
    rightCart := .of_hasPullback _ _
    marks := (cartesianStableFamily (B).family s).prestable.marks
    section_eq := (cartesianStableFamily (B).family s).prestable.section_eq
    leftMarks := hm
    rightMarks := cartesianMarks_fst _ _ _ (B).family.prestable.section_eq }
  obtain ⟨W, C, hC, hEt, _⟩ := hc
  let Q := C i
  let _ : Etale Q.left := hEt i
  obtain ⟨a, ⟨ha, ha', c, hc, hcl, hcr⟩, _⟩ := hC i E
  change a ≫ Q.left = red at ha
  change a ≫ Q.right = s at ha'
  change c ≫ Q.projection = pullback.snd p s ≫ a at hc
  change c ≫ Q.toLeft = b at hcl
  change c ≫ Q.toRight = pullback.fst p s at hcr
  obtain ⟨d, hd, hd'⟩ := dual_smooth_lift Q.left a
    (by rw [Scheme.Hom.smoothLocus_eq_top]; trivial) (𝟙 _) ((Category.comp_id _).trans ha.symm)
  refine ⟨d ≫ Q.right, by rw [← Category.assoc, hd, ha'], ?_, ?_⟩
  · rw [Category.assoc,← Q.comm,← Category.assoc,hd',Category.id_comp]
  intro z hz
  constructor
  case mpr =>
    rintro ⟨u,hu,hu'⟩
    have h : u ≫ L.prestable.projection = d ≫ Q.left := hu'.trans hd'.symm
    let w := Q.leftCart.lift u d h
    have hw : w ≫ Q.projection = d := Q.leftCart.lift_snd _ _ _
    have he : red ≫ w = z ≫ c := by
      apply Q.leftCart.hom_ext
      · rw [Category.assoc, show w ≫ Q.toLeft = u from Q.leftCart.lift_fst _ _ _,
          hu, Category.assoc, hcl]
      · rw [Category.assoc, hw, hd, Category.assoc, hc, ← Category.assoc, hz, Category.id_comp]
    exact ⟨w ≫ Q.toRight, by rw [← Category.assoc, he, Category.assoc, hcr],
      by rw [Category.assoc,Q.rightCart.w,← Category.assoc,hw]⟩
  rintro ⟨v, hv, hv'⟩
  let w := Q.rightCart.lift v d hv'
  have hw : w ≫ Q.projection = d := Q.rightCart.lift_snd _ _ _
  have he : red ≫ w = z ≫ c := by
    apply Q.rightCart.hom_ext
    · rw [Category.assoc, show w ≫ Q.toRight = v from Q.rightCart.lift_fst _ _ _,
        hv, Category.assoc, hcr]
    · rw [Category.assoc, hw, hd, Category.assoc, hc, ← Category.assoc, hz, Category.id_comp]
  exact ⟨w ≫ Q.toLeft, by rw [← Category.assoc, he, Category.assoc, hcl],
    by rw [Category.assoc, Q.leftCart.w, ← Category.assoc, hw, hd']⟩

end WP.AlgebraicGeometry.MarkedCurves.SmoothingDensity
