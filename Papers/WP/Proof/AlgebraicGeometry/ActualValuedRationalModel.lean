import Papers.WP.Proof.AlgebraicGeometry.ActualValuedRationalMarks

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

open WP.Geometry.Prestable RelativeP1
variable [Algebra ℂ R] {I : Type}
    (ρ : ℂ[X] →+* R) (x : I → R)
local notation "P" => Line ℂ R ρ
local notation "q" => RelativeP1.toBase ℂ R ρ

/-- The modification of the given line carrying disjoint extensions of the finite
sections and infinity, including the actual sequence of smoothing charts. -/
structure Model where
  src : Scheme.{0}
  down : src ⟶ P
  marks : Option I → (B ⟶ src)
  steps : Chain (q) down
  image : ∀ i, marks i ≫ down = points R ρ x i
  axisAt : ∀ i, Nonempty (AxisChart (down ≫ q) (marks i))
  distinct : Pairwise fun i j => Disjoint (Set.range (marks i)) (Set.range (marks j))

theorem model_exists [IsDomain R] [ValuationRing R] [Finite I] (hx : Function.Injective x) :
    Nonempty (Model ρ x) := by
  classical
  let : Fintype I := Fintype.ofFinite I
  have := line_proper R ρ
  obtain ⟨T, f, t, hf, ht, ha, he⟩ :=
    separate _ (q) _ (points_chart R ρ x) (points_injective R ρ x hx) le_rfl
  have := hf.proper
  exact ⟨⟨T, f, t, hf, ht, ha, distinct_closed R ha he⟩⟩

namespace Model

variable {ρ x} (D : Model ρ x)
abbrev projection := D.down ≫ (q)

instance proper : IsProper D.projection := by
  have := line_proper R ρ
  have := D.steps.proper
  unfold projection
  infer_instance

theorem charts [Nontrivial R] : Charts D.projection :=
  D.steps.charts (line_charts R ρ)

instance flat [Nontrivial R] : Flat D.projection := D.charts.properties.1

instance lfp [Nontrivial R] : LocallyOfFinitePresentation D.projection :=
  D.charts.properties.2.1

theorem nodal [Nontrivial R] : HasActualNodalFieldFibres D.projection :=
  D.charts.properties.2.2.1

instance reduced [Nontrivial R] : GeometricallyReduced D.projection :=
  D.charts.properties.2.2.2

theorem section_eq (i : Option I) : D.marks i ≫ D.projection = 𝟙 B :=
  (D.axisAt i).some.section_eq

def smooth (i : Option I) : SmoothSectionNeighbourhood D.projection (D.marks i) :=
  (D.axisAt i).some.smooth

end Model

end WP.AlgebraicGeometry.MarkedCurves.SepTree
