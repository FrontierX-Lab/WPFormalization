import Papers.WP.Proof.AlgebraicGeometry.ActualNodalNormalizedConductorPoints
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizationClopenPowerCover

/-! Two original normalized conductor branches over the same node give
equal rational maps to the original curve from the two components. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {X : Scheme.{0}}
    [IsReduced X] [IsNoetherian X] (q : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType q]
    {n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X) (j : Fin (n + 1))

private abbrev D := actualNodalSingularScheme q
private abbrev B := actualNodalNormalizedConductor q
private abbrev N (k : Fin (n + 1)) :=
  actualIntegralSchemeNormalization (actualReducedCurveComponent (e k))
private abbrev T := (actualGenericStalkCoproductMap X).normalization
private abbrev f := (actualGenericStalkCoproductMap X).fromNormalization
private abbrev g := actualNodalSingularι q
private abbrev a : B q ⟶ T (X := X) := pullback.fst f (g q)
private abbrev b : B q ⟶ D q := pullback.snd f (g q)
private abbrev π := actualNormalizationComponentι q e
private abbrev ν (k : Fin (n + 1)) :=
  actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e k)) ≫
    actualReducedCurveComponentι (e k)

set_option maxRecDepth 3500 in
set_option maxHeartbeats 3900000 in
-- Lift each of the two actual conductor field points through its own original open component.
/-- An external conductor attachment is witnessed by two rational maps
on the original normalized components with the same map to the curve. -/
theorem actualNodalNormalizedComponents_rationalAttachment_of_externalBranch
    (hNodal : AtWorstNodal q) (hDim : topologicalKrullDim X ≤ 1)
    (hExternal : ∃ c ∈ (a q) ⁻¹' Set.range (π q e j),
      ∃ c' ∉ (a q) ⁻¹' Set.range (π q e j), b q c = b q c') :
    ∃ (k : Fin (n + 1)) (_ : k ≠ j) (x : Spec (CommRingCat.of K) ⟶ N e j)
      (y : Spec (CommRingCat.of K) ⟶ N e k),
      x ≫ ν e j ≫ q = 𝟙 _ ∧ x ≫ ν e j = y ≫ ν e k := by
  obtain ⟨c, hc, c', hc', hcc⟩ := hExternal
  have ht : a q c' ∈ ⨆ k, (π q e k).opensRange :=
    (actualNormalizationComponentι_iSup_opensRange q e).symm ▸ Opens.mem_top _
  obtain ⟨k, hk⟩ := Opens.mem_iSup.mp ht
  have hj : k ≠ j := fun h => hc' (h ▸ hk)
  let _ : IsFinite (f (X := X)) := actualGenericStalkNormalization_isFinite q e
  let _ : Finite ↥(B q) := actualNodalNormalizedConductor_finite q e hNodal hDim
  let qB := (a q ≫ f) ≫ q
  let _ : LocallyOfFiniteType qB := inferInstanceAs (LocallyOfFiniteType ((a q ≫ f) ≫ q))
  let point (z : B q) := finiteReducedScheme_rationalPoint qB z
  have hPoint (z : B q) : point z (IsLocalRing.closedPoint K) = z :=
    finiteReducedScheme_rationalPoint_apply qB z _
  have hRange {l : Fin (n + 1)} {z : B q} (hz : a q z ∈ Set.range (π q e l)) :
      Set.range (point z ≫ a q) ⊆ Set.range (π q e l) := by
    rintro _ ⟨p, rfl⟩
    rw [show p = IsLocalRing.closedPoint K from Subsingleton.elim _ _,
      Scheme.Hom.comp_apply, hPoint]
    exact hz
  let x := IsOpenImmersion.lift (π q e j) (point c ≫ a q) (hRange hc)
  let y := IsOpenImmersion.lift (π q e k) (point c' ≫ a q) (hRange hk)
  have hx : x ≫ π q e j = point c ≫ a q := IsOpenImmersion.lift_fac _ _ _
  have hy : y ≫ π q e k = point c' ≫ a q := IsOpenImmersion.lift_fac _ _ _
  have hν (l : Fin (n + 1)) : π q e l ≫ f = ν e l :=
    actualNormalizationComponentι_comp_normalization q e l
  have hSquare : a q ≫ f = b q ≫ g q := pullback.condition
  have hOver (z : B q) : (point z ≫ b q) ≫ (g q ≫ q) = 𝟙 _ := by
    calc
      _ = point z ≫ (b q ≫ g q) ≫ q := by simp only [Category.assoc]
      _ = point z ≫ qB := by rw [← hSquare]
      _ = _ := finiteReducedScheme_rationalPoint_ground qB z
  have hNode : point c ≫ b q = point c' ≫ b q := by
    apply ext_of_apply_closedPoint_eq (g q ≫ q) (hOver c) (hOver c')
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hPoint, hPoint]
    exact hcc
  have hxa : x ≫ ν e j = point c ≫ a q ≫ f := by
    rw [← hν, ← Category.assoc, hx, Category.assoc]
  have hya : y ≫ ν e k = point c' ≫ a q ≫ f := by
    rw [← hν, ← Category.assoc, hy, Category.assoc]
  refine ⟨k, hj, x, y, ?_, ?_⟩
  · rw [← Category.assoc, hxa, hSquare, ← Category.assoc]
    exact hOver c
  · rw [hxa, hya, hSquare, ← Category.assoc, ← Category.assoc, hNode]

end WP.AlgebraicGeometry.MarkedCurves
