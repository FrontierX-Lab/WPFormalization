import Papers.WP.Proof.AlgebraicGeometry.StableMarkedEffectiveOpenGluing

/-! Conversion of the actual Cartesian overlap maps of a family to the
scheme gluing data, including the induced triple-overlap transitions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}} (𝒰 : S.OpenCover) {X : 𝒰.I₀ → Scheme.{0}}
  (p : ∀ i, X i ⟶ 𝒰.X i)

/-- The restriction of the first total-scheme chart to the actual base
overlap with the second chart. -/
abbrev chartOverlap (i j : 𝒰.I₀) : Scheme.{0} :=
  pullback (p i ≫ 𝒰.f i) (𝒰.f j)

abbrev chartOverlapFst (i j : 𝒰.I₀) : chartOverlap 𝒰 p i j ⟶ X i :=
  pullback.fst _ _

abbrev chartOverlapSnd (i j : 𝒰.I₀) : chartOverlap 𝒰 p i j ⟶ 𝒰.X j :=
  pullback.snd _ _

/-- A transition between the two actual restrictions, preserving both base
legs. The triple cocycle is imposed on the induced triple restriction. -/
structure CartesianOverlapTransitions where
  map : ∀ i j, chartOverlap 𝒰 p i j ⟶ chartOverlap 𝒰 p j i
  left : ∀ i j, map i j ≫ chartOverlapSnd 𝒰 p j i = chartOverlapFst 𝒰 p i j ≫ p i
  right : ∀ i j, map i j ≫ chartOverlapFst 𝒰 p j i ≫ p j = chartOverlapSnd 𝒰 p i j
  self : ∀ i, map i i = 𝟙 _

namespace CartesianOverlapTransitions
variable {𝒰 p} (t : CartesianOverlapTransitions 𝒰 p)

local notation "f₀" => chartOverlapFst 𝒰 p
local notation "r" => chartOverlapSnd 𝒰 p

/-- The induced map between the true triple restrictions, with the two
base legs identified through the original outer pullback equality. -/
def triple (i j k : 𝒰.I₀) : pullback (f₀ i j) (f₀ i k) ⟶ pullback (f₀ j k) (f₀ j i) := by
  let l := pullback.fst (f₀ i j) (f₀ i k)
  let m := pullback.snd (f₀ i j) (f₀ i k)
  let e := l ≫ t.map i j
  have h : (e ≫ f₀ j i) ≫ (p j ≫ 𝒰.f j) = (m ≫ r i k) ≫ 𝒰.f k := by
    calc
      _ = l ≫ r i j ≫ 𝒰.f j := by simp only [e, Category.assoc, reassoc_of% t.right]
      _ = (l ≫ f₀ i j) ≫ (p i ≫ 𝒰.f i) := by
        rw [Category.assoc, pullback.condition]
      _ = (m ≫ f₀ i k) ≫ (p i ≫ 𝒰.f i) := by rw [pullback.condition]
      _ = _ := by rw [Category.assoc, pullback.condition, Category.assoc]
  let e' : pullback (f₀ i j) (f₀ i k) ⟶ chartOverlap 𝒰 p j k :=
    pullback.lift (e ≫ f₀ j i) (m ≫ r i k) h
  exact pullback.lift e' e (by
    exact pullback.lift_fst _ _ _)

@[reassoc, simp]
theorem triple_snd (i j k : 𝒰.I₀) :
    t.triple i j k ≫ pullback.snd (f₀ j k) (f₀ j i) =
      pullback.fst (f₀ i j) (f₀ i k) ≫ t.map i j :=
  pullback.lift_snd _ _ _

private theorem isIso_overlap_self (i : 𝒰.I₀) : IsIso (f₀ i i) := by
  let inv : X i ⟶ chartOverlap 𝒰 p i i := pullback.lift (𝟙 _) (p i) (by simp)
  have h : inv ≫ f₀ i i = 𝟙 _ := pullback.lift_fst _ _ _
  refine ⟨⟨inv, ?_, h⟩⟩
  apply (cancel_mono (f₀ i i)).mp
  rw [Category.assoc, h, Category.comp_id, Category.id_comp]

/-- Canonical scheme gluing data directly from the actual local overlaps. -/
def glueData (hCocycle : ∀ i j k, t.triple i j k ≫ t.triple j k i ≫ t.triple k i j = 𝟙 _) :
    Scheme.GlueData.{0} where
  J := 𝒰.I₀
  U := X
  V := fun ⟨i,j⟩ => chartOverlap 𝒰 p i j
  f := chartOverlapFst 𝒰 p
  f_id := isIso_overlap_self
  t := t.map
  t_id := t.self
  t' := t.triple
  t_fac := t.triple_snd
  cocycle := hCocycle
  f_open _ _ := inferInstance

@[simp]
theorem glueData_maps_over (hCocycle : ∀ i j k,
    t.triple i j k ≫ t.triple j k i ≫ t.triple k i j = 𝟙 _) (i j : 𝒰.I₀) :
    (t.glueData hCocycle).f i j ≫ p i ≫ 𝒰.f i =
      ((t.glueData hCocycle).t i j ≫ (t.glueData hCocycle).f j i) ≫ p j ≫ 𝒰.f j := by
  change f₀ i j ≫ (p i ≫ 𝒰.f i) = (t.map i j ≫ f₀ j i) ≫ p j ≫ 𝒰.f j
  rw [pullback.condition, Category.assoc, reassoc_of% t.right]

@[simp]
theorem glueData_opensRange (hCocycle : ∀ i j k,
    t.triple i j k ≫ t.triple j k i ≫ t.triple k i j = 𝟙 _) (i j : 𝒰.I₀) :
    (p i ≫ 𝒰.f i) ⁻¹ᵁ (𝒰.f j).opensRange = ((t.glueData hCocycle).f i j).opensRange := by
  exact (Scheme.Hom.opensRange_pullbackFst (𝒰.f j) (p i ≫ 𝒰.f i)).symm

end CartesianOverlapTransitions

end WP.AlgebraicGeometry.MarkedCurves
