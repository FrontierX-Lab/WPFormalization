import Papers.WP.Proof.AlgebraicGeometry.ActualValuedThreeSections

/-! Apply a contraction comparison on the two opens of an arbitrary field fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial TopologicalSpace
open WP.Geometry WP.AlgebraicGeometry.UniversalSmoothing
open scoped WP.Geometry.RelativeP1 WP.AlgebraicGeometry.UniversalSmoothing.BaseChange
  WP.AlgebraicGeometry.UniversalSmoothing.ActualOverlaps

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree

namespace Triples

open Generic RelativeP1 ConicContraction AxisChart

variable {R K : Type} [CommRing R] [Algebra ℂ R] [Field K]
    {S Y T V M : Scheme.{0}} {p : S ⟶ Spec (CommRingCat.of R)} [IsSeparated p]
    {z : Spec (CommRingCat.of R) ⟶ S} (F : AxisChart p z)
    (d : R) (D : Patch F.inc F.away.ι (F.projection d)) (φ : R →+* K)

local notation "ρ" => parameter d
local notation "σ" => φ.comp (ρ)
local notation "β" => Spec.map (CommRingCat.ofHom φ)
local notation "k₀" => Spec (CommRingCat.of K)
local notation "N" => BaseChange.polynomialChart ℂ R (ρ) true
local notation "C" => BaseChange.Fibre ℂ K (σ)
local notation "N'" => BaseChange.polynomialChart ℂ K (σ) true
local notation "α" => conicChange ℂ R (ρ) K φ (σ) rfl
local notation "G" => BaseChange.structureMorphism ℂ K (σ)
local notation "L" => RelativeP1.Line ℂ K (σ)
local notation "q" => RelativeP1.toBase ℂ K (σ)
local notation "Q" => RelativeP1.toBase ℂ R (ρ)

local notation "o" => IsLocalRing.closedPoint K

set_option maxHeartbeats 1700000 in
-- Paste the pullback squares on the two opens, and identify the marked tail coordinates.
theorem fibre_compare {I : Type} {r : T ⟶ S} {x : T ⟶ k₀}
    (hr : IsPullback r x p (β))
    {s : Y ⟶ D.src} {f : Y ⟶ T} (hf : IsPullback s f D.down r)
    {m : (C) ⟶ (L)} (hm : IsPullback (α) m (contract d) (lineMap (ρ) φ))
    (hground : m ≫ (q) = (G))
    (hshape : Shape m ((value (0 : K) ≫ (N')) o) ((value (1 : K) ≫ (N')) o))
    {w : I → (Spec (CommRingCat.of R) ⟶ D.src)} {i k' : I}
    (pair : TailPair F d D (w i) (w k'))
    (v : I → (k₀ ⟶ Y)) (hv : ∀ j, v j ≫ s = β ≫ w j)
    (hv' : ∀ j, v j ≫ f ≫ x = 𝟙 _) :
    Function.Surjective f ∧ Exceptional f (fun j => v j o) := by
  let b := pullback.fst F.inc r
  let l := pullback.snd F.inc r
  have hl : IsPullback b l F.inc r := IsPullback.of_hasPullback _ _
  have he : F.mapped d ≫ (Q) = F.inc ≫ p := by
    rw [AxisChart.mapped, Category.assoc, RelativeP1.polynomialChart_ground]
    exact F.base
  have hu := hl.paste_vert hr
  rw [← he] at hu
  let h := (line_square (ρ) φ).lift (b ≫ F.mapped d) (l ≫ x) (by
    rw [Category.assoc]
    exact hu.w)
  have hh : IsPullback b h (F.mapped d) (lineMap (ρ) φ) := hu.of_bot' (line_square (ρ) φ)
  have hh' : h ≫ (q) = l ≫ x := (line_square (ρ) φ).lift_snd _ _ _
  have : IsOpenImmersion h := MorphismProperty.of_isPullback hh
    (show IsOpenImmersion (F.mapped d) by unfold mapped; infer_instance)
  have : IsOpenImmersion l := MorphismProperty.of_isPullback hl inferInstance
  let j := pullback.fst f l
  let u := pullback.snd f l
  have hj : IsPullback j u f l := IsPullback.of_hasPullback _ _
  obtain ⟨t, ht, ht'⟩ := inside D hf hl hj
  have h₁ := ht.paste_horiz (IsPullback.of_hasPullback (F.mapped d) (contract d)).flip
  rw [hh.w] at h₁
  let a := hm.lift (t ≫ F.toConic d) (u ≫ h) (by
    rw [Category.assoc u]
    exact h₁.w)
  have ha : IsPullback a u m h := h₁.of_right' hm
  have ha₁ : a ≫ (α) = t ≫ F.toConic d := hm.lift_fst _ _ _
  have ha₂ : a ≫ (G) = j ≫ f ≫ x := by
    rw [← hground, ← Category.assoc, ha.w, Category.assoc, hh', ← Category.assoc j,
      hj.w, Category.assoc]
  obtain ⟨v₀, hv₀, h₀⟩ := section_in_chart F d D φ ht' ha₁ ha₂ pair.zero _ (hv i) (hv' i)
  obtain ⟨v₁, hv₁, h₁⟩ := section_in_chart F d D φ ht' ha₁ ha₂ pair.one _ (hv k') (hv' k')
  rw [map_zero] at h₀
  rw [map_one] at h₁
  apply compare hj ha (outside D hf hl F.cover) (i := i) (k := k')
    (u := v₀ o) (v := v₁ o)
  · exact congrArg (fun m => m o) hv₀
  · exact congrArg (fun m => m o) hv₁
  rw [← h₀, ← h₁] at hshape
  exact hshape

end Triples

end WP.AlgebraicGeometry.MarkedCurves.SepTree
