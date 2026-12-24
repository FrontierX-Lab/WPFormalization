import Papers.WP.Proof.AlgebraicGeometry.ActualConicContractionCoordinates

/-! Partial contraction of a conic smoothing onto the projective line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Polynomial
open WP.Geometry WP.Geometry.NodeAlgebra WP.Geometry.RelativeP1
open WP.AlgebraicGeometry.UniversalSmoothing WP.AlgebraicGeometry.UniversalCohomology
open scoped WP.Geometry.RelativeP1 WP.AlgebraicGeometry.UniversalSmoothing.BaseChange
  WP.AlgebraicGeometry.UniversalSmoothing.ActualOverlaps

namespace WP.AlgebraicGeometry.MarkedCurves.ConicContraction

variable (K R : Type) [Field K] [CommRing R] (ρ : Polynomial K →+* R)

local notation "Y" => BaseChange.Fibre K R ρ
local notation "A" => BaseChange.AffineQuotient K R ρ
local notation "p" => BaseChange.structureMorphism K R ρ
local notation "a" => BaseChange.scalarValue K R ρ
local notation "q" => BaseChange.quotientChart K R ρ
local notation "W" => BaseChange.polynomialChart K R ρ
local notation "H" => RelativeP1.polynomialChart K R ρ
local notation "L" => RelativeP1.Line K R ρ

variable (b : Bool)

def infinity : Bool → (Spec (CommRingCat.of (Polynomial R)) ⟶ L)
  | false => H (!b)
  | true => tailX K R ρ ≫ H b

def centre : Spec (CommRingCat.of A) ⟶ L := affineX K R ρ ≫ H b

def chart : (i : Fin 3) → BaseChange.chartModel K R ρ i ⟶ L :=
  Fin.cases (infinity K R ρ b false)
    (Fin.cases (infinity K R ρ b true)
      (Fin.cases (centre K R ρ b) (fun i => False.elim (Nat.not_lt_zero _ i.isLt))))

theorem near_centre (i : Bool) : ActualOverlaps.laurentToPolynomial R ≫ infinity K R ρ b i =
    centralMorphism K R ρ i ≫ centre K R ρ b := by
  cases i
  · exact overlap K R ρ b
  change _ ≫ tailX K R ρ ≫ H b = _ ≫ affineX K R ρ ≫ H b
  rw [← Category.assoc, ← Category.assoc, affineX_near]

theorem compatible {T : Scheme.{0}} (i : Bool)
    (x : T ⟶ Spec (CommRingCat.of (Polynomial R))) (y : T ⟶ Spec (CommRingCat.of A))
    (h : x ≫ W i = y ≫ q) :
    x ≫ infinity K R ρ b i = y ≫ centre K R ρ b := by
  let E := BaseChange.zChartQuotientIso K R ρ
  let d := ActualOverlaps.laurentIntersection_isPullback K R ρ i
  have h' : x ≫ W i = (y ≫ E.inv) ≫ BaseChange.zToFibre K R ρ := by
    rw [Category.assoc]
    exact h
  let u := d.lift x (y ≫ E.inv) h'
  have hx : u ≫ ActualOverlaps.laurentToPolynomial R = x := d.lift_fst _ _ _
  have hy : u ≫ centralMorphism K R ρ i = y := by
    rw [centralMorphism, ← Category.assoc]
    change (u ≫ ActualOverlaps.laurentToZ K R ρ i) ≫ E.hom = y
    rw [show u ≫ ActualOverlaps.laurentToZ K R ρ i = y ≫ E.inv from d.lift_snd _ _ _,
      Category.assoc, E.inv_hom_id, Category.comp_id]
  rw [← hx, ← hy, Category.assoc, near_centre, Category.assoc]

theorem between {T : Scheme.{0}}
    (x y : T ⟶ Spec (CommRingCat.of (Polynomial R))) (h : x ≫ W false = y ≫ W true) :
    x ≫ infinity K R ρ b false = y ≫ infinity K R ρ b true := by
  have hh : Set.range (x ≫ W false) ⊆ Set.range (q) := by
    change Set.range (x ≫ W false) ⊆ (q).opensRange
    rw [BaseChange.quotientChart_range]
    apply Set.Subset.trans _ (BaseChange.infinity_intersection_le_central K R ρ)
    rw [← BaseChange.polynomialChart_range, ← BaseChange.polynomialChart_range]
    rintro _ ⟨z, rfl⟩
    exact ⟨⟨x z, rfl⟩, y z, congrArg (fun t => t z) h.symm⟩
  let t := IsOpenImmersion.lift (q) (x ≫ W false) hh
  have ht : t ≫ q = x ≫ W false := IsOpenImmersion.lift_fac _ _ _
  exact (compatible K R ρ b false x t ht.symm).trans
    (compatible K R ρ b true y t (ht.trans h).symm).symm

theorem agree {T : Scheme.{0}} (i j : Fin 3)
    (x : T ⟶ BaseChange.chartModel K R ρ i) (y : T ⟶ BaseChange.chartModel K R ρ j)
    (h : x ≫ BaseChange.chartMap K R ρ i = y ≫ BaseChange.chartMap K R ρ j) :
    x ≫ chart K R ρ b i = y ≫ chart K R ρ b j := by
  fin_cases i <;> fin_cases j
  · rw [(cancel_mono (BaseChange.chartMap K R ρ 0)).mp h]
  · exact between K R ρ b x y h
  · exact compatible K R ρ b false x y h
  · exact (between K R ρ b y x h.symm).symm
  · rw [(cancel_mono (BaseChange.chartMap K R ρ 1)).mp h]
  · exact compatible K R ρ b true x y h
  · exact (compatible K R ρ b false y x h.symm).symm
  · exact (compatible K R ρ b true y x h.symm).symm
  · rw [(cancel_mono (BaseChange.chartMap K R ρ 2)).mp h]

/-- The two orientations of the contraction, with target the original relative line. -/
def morphism : Y ⟶ L :=
  (BaseChange.chartCover K R ρ).glueMorphisms (chart K R ρ b)
    (fun i j => agree K R ρ b i j _ _ pullback.condition)

@[reassoc]
theorem chart_morphism (i : Fin 3) :
    BaseChange.chartMap K R ρ i ≫ morphism K R ρ b = chart K R ρ b i :=
  (BaseChange.chartCover K R ρ).ι_glueMorphisms _ _ i

@[reassoc]
theorem polynomial_morphism (i : Bool) :
    W i ≫ morphism K R ρ b = infinity K R ρ b i := by
  cases i
  · exact chart_morphism K R ρ b 0
  exact chart_morphism K R ρ b 1

@[reassoc]
theorem central_morphism : q ≫ morphism K R ρ b = centre K R ρ b :=
  chart_morphism K R ρ b 2

end WP.AlgebraicGeometry.MarkedCurves.ConicContraction
