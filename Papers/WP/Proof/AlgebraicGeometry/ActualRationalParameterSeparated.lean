import Papers.WP.Proof.AlgebraicGeometry.ActualRationalOpenFamilyDescent

/-! Scheme gluing for monomorphic open charts of the original rational stable stack. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.RationalGluing

local notation "ground" => Spec (CommRingCat.of ℂ)

variable {n : ℕ} {A B C : Model n} {T S : Scheme.{0}}

variable {J : Type} {Y : J → Model n} (U : Union Y A)

namespace Union

include U in
/-- The glued parameter scheme is separated over the complex point. -/
theorem separated (hn : 3 ≤ n) : IsSeparated A.ground := by
  let p := A.ground
  let l := pullback.fst p p
  let r := pullback.snd p p
  obtain ⟨P, ⟨e⟩, hc, _⟩ := FourChart.closed_diagonal (l ≫ p)
    (cartesianStableFamily A.family l) (cartesianStableFamily A.family r) hn
  have t : (actualStableChartComparison p p A.family A.family).obj.RepresentableBy P := e
  obtain ⟨u, hu, hv⟩ := (comparison_iff _ _ _ _ t (𝟙 _) (𝟙 _)).mp ⟨rfl, ⟨𝟙 _⟩⟩
  obtain ⟨he, hf⟩ := (comparison_iff _ _ _ _ t (P.hom ≫ l) (P.hom ≫ r)).mpr
    ⟨𝟙 _, Category.id_comp _, Category.id_comp _⟩
  have h : P.hom ≫ l = P.hom ≫ r := U.unique _ _ ⟨he, hf⟩
  have h₁ : u ≫ P.hom = pullback.diagonal p := by
    apply pullback.hom_ext
    · rw [Category.assoc, hu, pullback.diagonal_fst]
    rw [Category.assoc, hv, pullback.diagonal_snd]
  have h₂ : (P.hom ≫ l) ≫ u = 𝟙 _ := by
    apply (cancel_mono P.hom).mp
    rw [Category.assoc, h₁, Category.id_comp]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.diagonal_fst, Category.comp_id]
    rw [Category.assoc, pullback.diagonal_snd, Category.comp_id]
    exact h
  have : IsIso u := ⟨P.hom ≫ l, hu, h₂⟩
  constructor
  change IsClosedImmersion (pullback.diagonal p)
  rw [← h₁]
  infer_instance

variable (q : T ⟶ ground) (D : StableMarkedCurveFamily T 0 n)
    {P : Over (pullback q A.ground)}
    (e : (actualStableChartComparison q A.ground D A.family).obj.RepresentableBy P)

local notation "L" => P.hom ≫ pullback.fst q A.ground
local notation "R" => P.hom ≫ pullback.snd q A.ground

include U e in
theorem projection_mono [Mono P.hom] : Mono (L) := by
  constructor
  intro X a b h
  have ha := (comparison_iff _ _ _ _ e (a ≫ L) (a ≫ R)).mpr ⟨a, rfl, rfl⟩
  have hb := (comparison_iff _ _ _ _ e (b ≫ L) (b ≫ R)).mpr ⟨b, rfl, rfl⟩
  rw [h] at ha
  have h' : a ≫ R = b ≫ R :=
    U.unique _ _ ⟨ha.1.symm.trans hb.1, ⟨inv ha.2.some ≫ hb.2.some⟩⟩
  apply (cancel_mono P.hom).mp
  apply pullback.hom_ext
  · rwa [Category.assoc, Category.assoc]
  rwa [Category.assoc, Category.assoc]

end Union

end WP.AlgebraicGeometry.MarkedCurves.RationalGluing
