import Papers.WP.Proof.AlgebraicGeometry.ActualFiveMarkedOppositePoles

/-! Compatibility of the actual five-point conic model with affine base change. -/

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
variable (τ : Polynomial K →+* R)
    (h : RelativeP1.coefficientMap K R τ = RelativeP1.coefficientMap K R ρ)


local notation "u" => left K R ρ τ h
local notation "v" => right K R ρ τ h
local notation "proj" => projection K R ρ τ h
local notation "N" => near K R ρ
local notation "F" => far K R ρ τ h
local notation "W'" => BaseChange.polynomialChart K R τ false

open WP.Geometry.Prestable
local notation "b" => BaseChange.scalarValue K R τ
local notation "T" => Spec (CommRingCat.of R)
local notation "E" => Spec (CommRingCat.of (Polynomial R))

variable {M : Type} [Field M] (y : Spec (CommRingCat.of M) ⟶ Spec (CommRingCat.of R))

local notation "Z" => pullback (proj) y
local notation "f" => pullback.fst (proj) y

theorem disjoint_on_left (ha : ∀ t, a ∈ (y t).asIdeal) :
    Disjoint ((f) ⁻¹' (leftStrip K R ρ τ h).marked)
      ((f) ⁻¹' Set.range (overLeft K R ρ τ h)) := by
  apply Set.disjoint_left.mpr
  intro x hx hl
  have he : a ∈ ((proj) (f x)).asIdeal := by
    change a ∈ ((f ≫ proj) x).asIdeal
    rw [pullback.condition]
    exact ha _
  change f x ∈ Set.range (pullback.fst (u) (W false)) at hl
  rw [Scheme.Pullback.range_fst] at hl
  exact disjoint_poles K R ρ (u (f x)) he hl hx.2

theorem disjoint_on_right (hb : ∀ t, b ∈ (y t).asIdeal) :
    Disjoint ((f) ⁻¹' (rightStrip K R ρ τ h).marked)
      ((f) ⁻¹' Set.range (overRight K R ρ τ h)) := by
  apply Set.disjoint_left.mpr
  intro x hx hr
  have he : b ∈ (BaseChange.structureMorphism K R τ (v (f x))).asIdeal := by
    change b ∈ ((f ≫ v ≫ BaseChange.structureMorphism K R τ) x).asIdeal
    rw [← projection_right, pullback.condition]
    exact hb _
  change f x ∈ Set.range (pullback.fst (v) (W')) at hr
  rw [Scheme.Pullback.range_fst] at hr
  exact disjoint_poles K R τ (v (f x)) he hr hx.2

/-- The two tails and the central torus yield three disjoint nonempty opens
on every field fibre whose smoothing parameters both vanish. -/
theorem three_lower [Finite (IrreducibleComponent (Z))]
    (ha : ∀ t, a ∈ (y t).asIdeal) (hb : ∀ t, b ∈ (y t).asIdeal) :
    3 ≤ Nat.card (IrreducibleComponent (Z)) := by
  let U := Set.range (overRight K R ρ τ h)
  let V := Set.range (overLeft K R ρ τ h)
  let P := (leftStrip K R ρ τ h).marked
  let Q := (rightStrip K R ρ τ h).marked
  have hp := disjoint_on_left K R ρ τ h y ha
  have hq := disjoint_on_right K R ρ τ h y hb
  have hm (i : Fin 5) : ∃ z : ↥(Z), f z = marks K R ρ τ h i (y (IsLocalRing.closedPoint M)) := by
    let e := pullback.lift (y ≫ marks K R ρ τ h i) (𝟙 _) (by
      rw [Category.assoc, section_eq, Category.comp_id, Category.id_comp] :
        (y ≫ marks K R ρ τ h i) ≫ proj = 𝟙 _ ≫ y)
    exact ⟨e (IsLocalRing.closedPoint M),
      congrArg (fun g => g (IsLocalRing.closedPoint M))
        (show e ≫ f = y ≫ marks K R ρ τ h i from pullback.lift_fst _ _ _)⟩
  apply three_opens ((f) ⁻¹' P) ((f) ⁻¹' Q) ((f) ⁻¹' (U ∩ V))
  · exact (leftStrip K R ρ τ h).open_marked.preimage (f).continuous
  · exact (rightStrip K R ρ τ h).open_marked.preimage (f).continuous
  · exact (((overRight K R ρ τ h).isOpenEmbedding.isOpen_range).inter
      (overLeft K R ρ τ h).isOpenEmbedding.isOpen_range).preimage (f).continuous
  · obtain ⟨z, hz⟩ := hm 0
    refine ⟨z, ?_⟩
    change f z ∈ P
    rw [hz]
    exact left_marked K R ρ τ h 0 _
  · obtain ⟨z, hz⟩ := hm 3
    refine ⟨z, ?_⟩
    change f z ∈ Q
    rw [hz]
    exact right_marked K R ρ τ h 0 _
  · obtain ⟨z, hz⟩ := hm 2
    refine ⟨z, ?_⟩
    change f z ∈ U ∩ V
    rw [hz]
    let t := y (IsLocalRing.closedPoint M)
    change onCentre K R ρ τ h t ∈ Set.range (pullback.fst (v) (W')) ∩
      Set.range (pullback.fst (u) (W false))
    rw [Scheme.Pullback.range_fst, Scheme.Pullback.range_fst]
    exact ⟨⟨value R 1 t, congrArg (fun g => g t) (onCentre_right K R ρ τ h).symm⟩,
      value R 1 t, congrArg (fun g => g t) (onCentre_left K R ρ τ h).symm⟩
  · exact Set.disjoint_left.mpr fun _ h₁ h₂ => Set.disjoint_left.mp hp h₁ h₂.1
  · exact Set.disjoint_left.mpr fun _ h₁ h₂ => Set.disjoint_left.mp hp h₁ h₂.2
  exact Set.disjoint_left.mpr fun _ h₁ h₂ => Set.disjoint_left.mp hq h₁ h₂.1

end WP.AlgebraicGeometry.MarkedCurves.ConicContraction
