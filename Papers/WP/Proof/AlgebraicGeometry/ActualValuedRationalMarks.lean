import Papers.WP.Proof.AlgebraicGeometry.ActualValuedConicFlatNodal

/-! Separating marked sections over valuation rings. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial TopologicalSpace
open WP.Geometry WP.AlgebraicGeometry.UniversalSmoothing
open scoped WP.Geometry.RelativeP1 WP.AlgebraicGeometry.UniversalSmoothing.BaseChange
  WP.AlgebraicGeometry.UniversalSmoothing.ActualOverlaps

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree

variable {R : Type} [CommRing R] {S T U V W Y Z : Scheme.{0}}
local notation "B" => Spec (CommRingCat.of R)
local notation "A" => Spec (CommRingCat.of (Polynomial R))

open RelativeP1 AxisChart

variable (R : Type) [CommRing R] (ρ : ℂ[X] →+* R) {I : Type}
local notation "P" => RelativeP1.Line ℂ R ρ
local notation "q" => RelativeP1.toBase ℂ R ρ
local notation "H" => RelativeP1.polynomialChart ℂ R ρ

def points (x : I → R) : Option I → (Spec (CommRingCat.of R) ⟶ P)
  | none => value 0 ≫ H true
  | some i => value (x i) ≫ H false

theorem points_chart (x : I → R) (i : Option I) :
    Nonempty (AxisChart (q) (points R ρ x i)) := by
  cases i with
  | none =>
    exact AxisChart.recenter (H true) (𝟙 _) ((Category.id_comp _).trans
      (RelativeP1.polynomialChart_ground ℂ R ρ true).symm) rfl (Category.comp_id _)
  | some i =>
    exact AxisChart.recenter (H false) (𝟙 _) ((Category.id_comp _).trans
      (RelativeP1.polynomialChart_ground ℂ R ρ false).symm) rfl (Category.comp_id _)

theorem points_injective [IsLocalRing R] (x : I → R) (hx : Function.Injective x) :
    Function.Injective (points R ρ x) := by
  have hn (i : I) : points R ρ x (some i) ≠ points R ρ x none := by
    intro h
    exact ConicContraction.reciprocal_apart ℂ R ρ (r := x i) (s := 0) (by simp)
      (IsLocalRing.closedPoint R) _ (congrArg (fun f => f (IsLocalRing.closedPoint R)) h)
  intro i j e
  cases i <;> cases j
  · rfl
  · exact (hn _ e.symm).elim
  · exact (hn _ e).elim
  rename_i i j
  have ht : value (x i) = value (x j) := (cancel_mono (H false)).mp e
  have he := congrArg CommRingCat.Hom.hom (Spec.map_injective ht)
  exact congrArg some (hx (eval_X.symm.trans ((DFunLike.congr_fun he X).trans eval_X)))

theorem line_charts [Algebra ℂ R] [Nontrivial R] : Charts (q) := by
  intro z
  obtain ⟨i, y, hy⟩ := (RelativeP1.twoChartCover ℂ R ρ).exists_eq z
  change Bool at i
  refine ⟨_, H i, y, 1, BaseChange.polynomialChart ℂ R (parameter 1) true,
    hy, one_ne_zero, inferInstance, inferInstance, ?_⟩
  exact (RelativeP1.polynomialChart_ground ℂ R ρ i).trans
    (BaseChange.polynomialChart_ground ℂ R (parameter 1) true).symm

theorem line_proper : IsProper (q) := MorphismProperty.pullback_snd _ _
  (ProjectiveLineRigidity.lineStructure_proper ℂ)

theorem distinct_closed [IsLocalRing R] {g : S ⟶ Spec (CommRingCat.of R)} [IsSeparated g]
    {t : I → (Spec (CommRingCat.of R) ⟶ S)} (h : ∀ i, Nonempty (AxisChart g (t i)))
    (hi : Function.Injective (fun i => t i (IsLocalRing.closedPoint R))) :
    Pairwise fun i j => Disjoint (Set.range (t i)) (Set.range (t j)) := by
  intro i j hij
  let F := (h i).some
  have hf : t j (IsLocalRing.closedPoint R) ∈ Set.range F.away.ι := by
    rw [Scheme.Opens.range_ι]
    rintro ⟨y, hy⟩
    have he := congrArg g hy
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, F.section_eq,
      (h j).some.section_eq] at he
    exact hij (hi ((congrArg (t i) he.symm).trans hy))
  obtain ⟨v, hv⟩ := lift_local F.away.ι _ hf
  rw [Set.disjoint_left]
  rintro _ hx ⟨y, hy⟩
  have hh := (v y).property
  exact hh (show F.away.ι (v y) ∈ Set.range (t i) by
    rw [← Scheme.Hom.comp_apply, hv, hy]; exact hx)

end WP.AlgebraicGeometry.MarkedCurves.SepTree
