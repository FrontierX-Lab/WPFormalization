import Papers.WP.Proof.AlgebraicGeometry.ActualStableUniversalExtraMark

/-! Adding a marked section preserves the representing scheme of the comparison. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

local notation "ground" => Spec (CommRingCat.of ℂ)

variable {T S W V : Scheme.{0}} {g n : ℕ} (q : T ⟶ ground) (p : S ⟶ ground)
    (G : StableMarkedCurveFamily T g (n + 1)) (F : StableMarkedCurveFamily S g n)

namespace MarkedChartSpan
open FreshMark

variable {q p}
    (hG : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb G))
    (C : MarkedChartSpan q p (actualStableSelectedMarks Fin.castSuccEmb G hG) F W)

local notation "H" => actualStableSelectedMarks Fin.castSuccEmb G hG
local notation "a" => G.prestable.marks (Fin.last n)
local notation "u" => base F
local notation "v" => pullback.fst F.prestable.projection u
local notation "w" => pullback.snd F.prestable.projection u

variable [SmoothOfRelativeDimension 1 F.prestable.projection]

local notation "z" => extra G F hG C
local notation "k" => newParameter G F hG C
local notation "E" => withExtra G F hG C

private theorem parameter_eq (D : MarkedChartSpan q (u ≫ p) G (family F) V)
    (f : V ⟶ W) (hf : f ≫ C.left = D.left)
    (m : D.curve ⟶ C.curve) (hm : m ≫ C.projection = D.projection ≫ f)
    (hl : m ≫ C.toLeft = D.toLeft) (hr : m ≫ C.toRight = D.toRight ≫ v) :
    f ≫ k = D.right := by
  have he : D.marks (Fin.last n) ≫ m = f ≫ z := by
    apply C.leftCart.hom_ext
    · rw [Category.assoc, hl, D.leftMarks, Category.assoc f, extra_left,
        ← Category.assoc f, hf]
    · rw [Category.assoc, hm, ← Category.assoc, D.section_eq, Category.id_comp, Category.assoc f,
        extra_section, Category.comp_id]
  apply (cancel_mono (point F)).mp
  rw [Category.assoc, newParameter_point, ← Category.assoc, ← he, Category.assoc, hr,
    ← Category.assoc, D.rightMarks, Category.assoc D.right, new_mark]

/-- A universal comparison remains universal after adjoining a new section to the chart.
Only the shorter test family must be stable, and only the chart must be smooth. -/
theorem universal_withExtra (hc : C.Universal) : (E).Universal := by
  intro V D
  let B := withoutExtra G F hG D
  obtain ⟨f, ⟨hl, _, m, hm, hm₁, hm₂⟩, hu⟩ := hc B
  have hfk : f ≫ k = D.right := parameter_eq G F hG C D f hl m hm hm₁ hm₂
  have h₁ : (E).toRight ≫ v = C.toRight := C.liftRight_fst u k
    (newParameter_base G F hG C)
  have h₂ : (E).toRight ≫ w = C.projection ≫ k := C.liftRight_snd u k
    (newParameter_base G F hG C)
  refine ⟨f, ⟨hl, hfk, m, hm, hm₁, ?_⟩, ?_⟩
  · apply pullback.hom_ext
    · rw [Category.assoc m, h₁]
      exact hm₂
    · rw [Category.assoc m, h₂, ← Category.assoc m, hm]
      change (D.projection ≫ f) ≫ k = _
      rw [Category.assoc D.projection, hfk]
      exact D.rightCart.w.symm
  rintro j ⟨hj, hj', x, hx, hx₁, hx₂⟩
  apply hu
  refine ⟨hj, ?_, x, hx, hx₁, ?_⟩
  · change j ≫ C.right = D.right ≫ u
    rw [← newParameter_base G F hG C, ← Category.assoc, show j ≫ k = D.right from hj']
  · change x ≫ C.toRight = D.toRight ≫ v
    rw [← h₁, ← Category.assoc, hx₂]

end MarkedChartSpan

namespace FreshMark

variable {m : ℕ} (B : Bool → Scheme.{0}) (b : ∀ i, B i ⟶ ground)
    (A : ∀ i, StableMarkedCurveFamily (B i) 1 m)

/-- A pair of smooth charts with universal Cartesian comparisons on every smooth
test family. The representing bases have jointly surjective étale maps to the test. -/
def JointSmoothAtlas : Prop :=
  (∀ i, SmoothOfRelativeDimension 1 (A i).prestable.projection) ∧
  ∀ {R : Scheme.{0}} (r : R ⟶ ground) (D : StableMarkedCurveFamily R 1 m),
    SmoothOfRelativeDimension 1 D.prestable.projection →
      ∃ (Y : Bool → Scheme.{0}) (C : ∀ i, MarkedChartSpan r (b i) D (A i) (Y i)),
        (∀ i, (C i).Universal) ∧ (∀ i, Etale (C i).left) ∧
          ∀ x : R, ∃ (i : Bool) (z : Y i), (C i).left z = x

/-- On a smooth positive-genus family the last point can be forgotten as long
as one mark remains. -/
def dropLastPositive (q : T ⟶ ground) (G : StableMarkedCurveFamily T g (n + 1))
    (hg : 0 < g) (hn : 1 ≤ n) [SmoothOfRelativeDimension 1 G.prestable.projection] :
    StableMarkedCurveFamily T g n := by
  refine actualStableSelectedMarks Fin.castSuccEmb G ?_
  let i := Fin.castLEEmb hn
  let j := i.trans Fin.castSuccEmb
  have hs := actualSelectedOneStable q j G hg (actualMarkedIrreducibleFibres_of_smooth q G)
  intro K hK hAlg y
  let h := pullback.snd G.prestable.projection y
  let u := fibreMarks (actualPrestableSelectedMarks Fin.castSuccEmb G) y
  let v := fibreMarks (actualPrestableSelectedMarks j G) y
  let f : MarkedFamilyIso h h u u → MarkedFamilyIso h h v v := fun a =>
    ⟨a.iso, a.hom_over, fun k => a.marks (i k)⟩
  let : Finite (MarkedFamilyIso h h v v) := hs K y
  exact Finite.of_injective f (fun _ _ he => MarkedFamilyIso.ext_iso (congrArg
    (fun z : MarkedFamilyIso h h v v => z.iso) he))

/-- On adjoining a point, the two original comparison maps to the given test
scheme are unchanged. In particular étaleness and joint surjectivity persist. -/
theorem jointSmoothAtlas_succ (hm : 1 ≤ m) (h : JointSmoothAtlas B b A) :
    ∃ (U : Bool → Scheme.{0}) (s : ∀ i, U i ⟶ ground)
      (H : ∀ i, StableMarkedCurveFamily (U i) 1 (m + 1)), JointSmoothAtlas U s H := by
  let : ∀ i, SmoothOfRelativeDimension 1 (A i).prestable.projection := h.1
  refine ⟨fun i => parameter (A i), fun i => base (A i) ≫ b i, fun i => family (A i),
    fun i => family_smooth (A i), ?_⟩
  intro R r D hD
  let P := dropLastPositive r D (by decide) hm
  obtain ⟨Y, C, hc, he, hs⟩ := h.2 r P hD
  exact ⟨Y, fun i => MarkedChartSpan.withExtra D (A i) P.stable (C i),
    fun i => MarkedChartSpan.universal_withExtra D (A i) P.stable (C i) (hc i), he, hs⟩

end FreshMark

end WP.AlgebraicGeometry.MarkedCurves
