import Papers.WP.Proof.AlgebraicGeometry.ActualClosedIdealUnitOffSupport
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedCanonicalSmoothComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedComponentConductorLine
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizationClopenPowerCover

/-! The original conductor has no support on the genuine normalized
smooth locus, where the two actual canonical lines give the literal
comparison to the conductor twist. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
  {X : Scheme.{0}} [IsReduced X] [IsNoetherian X]
  (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q]
  {n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X) (j : Fin (n + 1))

private abbrev N := actualIntegralSchemeNormalization (actualReducedCurveComponent (e j))
private abbrev f := (actualGenericStalkCoproductMap X).fromNormalization
private abbrev v := actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j)) ≫
  actualReducedCurveComponentι (e j)
private abbrev a := actualNormalizationComponentι q e j
private abbrev d := actualNormalizedComponentConductorι q e j
private abbrev S := actualNodalSmoothComplement q
private abbrev u := pullback.fst (v e j) (S q).ι
private abbrev D := actualNodalNormalizedConductor q
private abbrev d₀ := pullback.fst (f (X := X)) (actualNodalSingularι q)

set_option maxHeartbeats 1600000 in
-- Apply the two true pullback squares to the same original normalized conductor point.
omit [IsAlgClosed K] in
/-- The original normalized smooth locus and its actual conductor
have disjoint images in the same original normalized component. -/
theorem actualNormalizedComponent_smoothComplement_disjoint_conductor :
    Disjoint (Set.range (u q e j)) (Set.range (d q e j)) := by
  apply Set.disjoint_left.mpr
  intro x hx hd
  obtain ⟨p, rfl⟩ := hx
  obtain ⟨z, hz⟩ := (actualNormalizedComponentConductorι_range q e j ▸ hd)
  let w := pullback.snd (v e j) (S q).ι
  let b := pullback.snd (f (X := X)) (actualNodalSingularι q)
  let E := actualGenericStalkNormalization_componentsIso e q
  have h : E.hom (d₀ q z) =
      Sigma.ι (fun k ↦ actualIntegralSchemeNormalization (actualReducedCurveComponent (e k))) j
        (u q e j p) := hz
  have hD : d₀ q z = a q e j (u q e j p) := by
    have h' := congrArg E.inv h
    change (E.hom ≫ E.inv) (d₀ q z) = a q e j (u q e j p) at h'
    rw [Iso.hom_inv_id] at h'
    exact h'
  have hV : v e j (u q e j p) = f (X := X) (d₀ q z) := by
    rw [hD]
    exact (congrArg (fun m : N e j ⟶ X ↦ m (u q e j p))
      (actualNormalizationComponentι_comp_normalization q e j)).symm
  have hS : (S q).ι (w p) = actualNodalSingularι q (b z) :=
    (congrArg (fun m : pullback (v e j) (S q).ι ⟶ X ↦ m p)
      (pullback.condition (f := v e j) (g := (S q).ι))).symm.trans
      (hV.trans (congrArg (fun m : D q ⟶ X ↦ m z)
        (pullback.condition (f := f (X := X)) (g := actualNodalSingularι q))))
  exact (w p).property ⟨b z, hS.symm⟩

set_option maxHeartbeats 1300000 in
-- Compare the actual original line with the literal normalized Hom through the unit ideal off its support.
/-- On the genuine smooth portion of the normalized component, the
original normalized canonical pullback agrees with the actual
normalized conductor logarithmic twist by the canonical unit identification. -/
def actualNormalizedCanonicalConductorTwist_compareOnSmoothComplement
    [X.IsSeparated] [(N e j).IsSeparated]
    (C : ∀ x : X, ActualRelativeCanonicalModuleFrame q x)
    (A : ∀ y : N e j, ActualRelativeCanonicalModuleFrame (v e j ≫ q) y)
    (hNodal : AtWorstNodal q) (hDim : topologicalKrullDim X ≤ 1) :
    let j₀ := u q e j
    (Scheme.Modules.pullback j₀).obj
      ((Scheme.Modules.pullback (v e j)).obj (actualCanonicalModuleAtlasLine C)) ≅
    (Scheme.Modules.pullback j₀).obj
      (actualNormalizedComponentConductorTwist q e j (actualCanonicalModuleAtlasLine A)) := by
  let j₀ := u q e j
  let M := actualCanonicalModuleAtlasLine A
  let I := actualNormalizedComponentConductorIdealModule q e j
  let B := (Scheme.Modules.pullback j₀).obj M
  let β := comparison j₀ I M
  let _ : IsIso β := actualNormalizedComponentConductorTwist_homComparison_isIso q e j
    hNodal hDim j₀ M
  let E : (Scheme.Modules.pullback j₀).obj I ≅ unit _ :=
    actualClosedIdeal_pullbackUnit_of_disjoint (d q e j) j₀
      (actualNormalizedComponent_smoothComplement_disjoint_conductor q e j)
  exact actualNormalizedCanonical_compareOnOriginalSmoothComplement e j C A ≪≫
    (homUnitIso _ B).symm ≪≫ (homIso _ E (Iso.refl B)).symm ≪≫ (asIso β).symm

end WP.AlgebraicGeometry.MarkedCurves
