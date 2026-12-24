import Papers.WP.Proof.AlgebraicGeometry.ActualRationalUnionComparison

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

open SelectedChart

theorem two_id (hn : 4 ≤ n) (D : StableMarkedCurveFamily T 0 n) :
    TwoComponents (cartesianStableFamily D (𝟙 T)) ↔ TwoComponents D := by
  rw [two_iff _ hn, two_iff _ hn]
  refine forall_congr' fun K => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun y => exists_congr fun i => ?_
  rw [at_pullback_iff, Category.comp_id]

/-- Exact representability of the two-component open subfunctor of the original
stable family stack, including existence of the unique parameter on arbitrary tests. -/
def RepresentsTwo (A : Model n) : Prop :=
  ∀ {T : Scheme.{0}} (q : T ⟶ ground) (D : StableMarkedCurveFamily T 0 n),
    ∃ P : Over (pullback q A.ground),
      Nonempty ((actualStableChartComparison q A.ground D A.family).obj.RepresentableBy P) ∧
      let p := P.hom ≫ pullback.fst q A.ground
      IsOpenImmersion p ∧ Etale p ∧
      (∀ {V : Scheme.{0}} (s : V ⟶ T),
        TwoComponents (cartesianStableFamily D s) ↔ Set.range s ⊆ Set.range p) ∧
      (TwoComponents D ↔ IsIso p) ∧
      (TwoComponents D ↔ ∃! a : T ⟶ A.base, a ≫ A.ground = q ∧
        Nonempty (D ⟶ cartesianStableFamily A.family a))

theorem RepresentsTwo.family (hn : 4 ≤ n) (h : RepresentsTwo A) : TwoComponents A.family := by
  obtain ⟨P, ⟨e⟩, _, _, he, _⟩ := h A.ground A.family
  obtain ⟨u, hu, _⟩ := (comparison_iff _ _ _ _ e (𝟙 _) (𝟙 _)).mp ⟨rfl, ⟨𝟙 _⟩⟩
  apply (two_id hn _).mp
  apply (he (𝟙 _)).mpr
  rintro _ ⟨x, rfl⟩
  exact ⟨u x, congrArg (fun a => a x) hu⟩

theorem classify_iff {J : Type} {Y : J → Model n} (U : Union Y A)
    (q : T ⟶ ground) (D : StableMarkedCurveFamily T 0 n) {P : Over (pullback q A.ground)}
    (e : (actualStableChartComparison q A.ground D A.family).obj.RepresentableBy P)
    [Mono (P.hom ≫ pullback.fst q A.ground)] :
    IsIso (P.hom ≫ pullback.fst q A.ground) ↔
      ∃! a : T ⟶ A.base, a ≫ A.ground = q ∧ Nonempty (D ⟶ cartesianStableFamily A.family a) := by
  let l := P.hom ≫ pullback.fst q A.ground
  let r := P.hom ≫ pullback.snd q A.ground
  constructor
  · intro h
    let a := inv l ≫ r
    obtain ⟨ha, hb⟩ := (comparison_iff _ _ _ _ e (𝟙 _) a).mpr
      ⟨inv l, IsIso.inv_hom_id _, rfl⟩
    rw [Category.id_comp] at ha
    let m : D ⟶ cartesianStableFamily A.family a :=
      (cartesianStableFamilyIdentity.app D).inv ≫ hb.some
    refine ⟨a, ⟨ha.symm, ⟨m⟩⟩, ?_⟩
    rintro b ⟨hc, ⟨k⟩⟩
    exact U.unique _ _ ⟨hc.trans ha, ⟨inv k ≫ m⟩⟩
  rintro ⟨a, ⟨ha, ⟨k⟩⟩, _⟩
  obtain ⟨u, hu, _⟩ := (comparison_iff _ _ _ _ e (𝟙 _) a).mp
    ⟨(Category.id_comp _).trans ha.symm, ⟨(cartesianStableFamilyIdentity.app D).hom ≫ k⟩⟩
  exact ⟨u, (cancel_mono l).mp (by rw [Category.assoc, hu, Category.id_comp, Category.comp_id]), hu⟩

/-- One separated scheme with an actual universal marked curve represents the entire
two-component open, simultaneously for every stable number of labels at least four. -/
theorem two_component_scheme (hn : 4 ≤ n) :
    ∃ A : Model n, LocallyOfFinitePresentation A.ground ∧ IsSeparated A.ground ∧
      TwoComponents A.family ∧ RepresentsTwo A := by
  obtain ⟨Y, hY, h⟩ := two_component_atlas hn
  have ho (i : Fin 4 ↪ Fin n) : OpenModel (Y i) := by
    intro S q D
    obtain ⟨Z, d, hp, _⟩ := h q D
    exact ⟨Z i, d i, (hp i).1⟩
  obtain ⟨A, hA, ⟨U⟩⟩ := union_exists (by omega) ho (fun i => (hY i).1)
  refine ⟨A, hA, U.separated (by omega), ?_⟩
  suffices hr : RepresentsTwo A from ⟨RepresentsTwo.family hn hr, hr⟩
  intro S q D
  obtain ⟨Z, d, hz, he, hs⟩ := h q D
  obtain ⟨P, ⟨e⟩, hc, _⟩ := FourChart.closed_diagonal (pullback.fst q A.ground ≫ q)
    (cartesianStableFamily D (pullback.fst q A.ground))
    (cartesianStableFamily A.family (pullback.snd q A.ground)) (by omega)
  have t : (actualStableChartComparison q A.ground D A.family).obj.RepresentableBy P := e
  let p := P.hom ≫ pullback.fst q A.ground
  obtain ⟨hp, hu⟩ := U.projection_open q D t Z (fun i => (d i).some) (fun i => (hz i).1)
  have hi : TwoComponents D ↔ IsIso p := by
    constructor
    · intro hD
      refine (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨hp, ⟨?_⟩⟩
      intro x
      change x ∈ Set.range (P.hom ≫ pullback.fst q A.ground)
      rw [hu]
      obtain ⟨i, y, rfl⟩ := hs hD x
      exact Set.mem_iUnion.mpr ⟨i, y, rfl⟩
    intro hI
    apply (two_id hn _).mp
    apply (he (𝟙 _)).mpr
    rw [← hu]
    exact fun x _ => p.homeomorph.surjective x
  refine ⟨P, ⟨t⟩, hp, inferInstanceAs (Etale p), ?_, hi, hi.trans (classify_iff U q D t)⟩
  intro V s
  rw [hu]
  exact he s

end WP.AlgebraicGeometry.MarkedCurves.RationalGluing
