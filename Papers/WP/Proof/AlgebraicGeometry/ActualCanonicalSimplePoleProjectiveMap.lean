import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalSimplePole
import Papers.WP.Proof.AlgebraicGeometry.ActualReciprocalProjectiveLineMap
import Papers.WP.Proof.AlgebraicGeometry.ActualPositivePoleCech

/-! A projective coordinate from the simple pole on the actual original curve.
The same formulas apply on the entire open, every test and every component. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.RelativeP1 WP.Geometry.GroundSections
open scoped WP.Geometry.RelativeP1

namespace WP.AlgebraicGeometry.MarkedCurves.ActualMarkSimplePole

variable {S X Z : Scheme.{0}} {σ : S ⟶ X} [IsClosedImmersion σ] {W : X.Opens}
    (s : ActualMarkSimplePole σ W) (i : Z ⟶ X)

private abbrev poleOpen := i ⁻¹ᵁ s.U.val
private abbrev V := i ⁻¹ᵁ (W ⊓ actualSectionComplement σ)
private abbrev t' := i.app s.U.val s.t
private abbrev a' := i.app s.U.val s.a
private abbrev f' := i.app (W ⊓ actualSectionComplement σ) s.f
private abbrev A := Z.basicOpen (1 + t' s i * a' s i)

private theorem restrict_app {U V : X.Opens} (h : V ≤ U) (r : Γ(X, U)) :
    actualPoleRestrict (i.preimage_mono h) (i.app U r) = i.app V (actualPoleRestrict h r) :=
  (ConcreteCategory.congr_hom (i.naturality (homOfLE h).op) r).symm

private theorem res_res {U V W : X.Opens} (k : W ≤ V) (h : V ≤ U)
    (z : Γ(X, U)) : openCoefficientRestriction k (openCoefficientRestriction h z) =
      openCoefficientRestriction (k.trans h) z := by
  rw [← RingHom.comp_apply, ← openCoefficientRestriction_trans]

include s in
private theorem cover_test (hi : i ⁻¹ᵁ W = ⊤) : poleOpen s i ⊔ V (W := W) (σ := σ) i = ⊤ := by
  apply top_unique
  intro z hz
  by_cases h : i z ∈ Set.range σ
  · exact Or.inl (s.covers h)
  · exact Or.inr ⟨show z ∈ i ⁻¹ᵁ W from hi.symm ▸ hz,h⟩

private theorem basic_test :
    Z.basicOpen (t' s i) = poleOpen s i ⊓ V (W := W) (σ := σ) i := by
  unfold t' poleOpen V
  rw [← Scheme.preimage_basicOpen, s.basic, ← Scheme.Hom.preimage_inf, ← inf_assoc,
    inf_eq_left.mpr s.inside]

private theorem pole_test :
    let D := poleOpen s i ⊓ V (W := W) (σ := σ) i
    actualPoleRestrict (inf_le_left : D ≤ poleOpen s i) (t' s i) ^ 1 *
      actualPoleRestrict (inf_le_right : D ≤ V (W := W) (σ := σ) i) (f' s i) =
      actualPoleRestrict (inf_le_left : D ≤ poleOpen s i) (1 + t' s i * a' s i) := by
  let B := W ⊓ actualSectionComplement σ
  let D := s.U.val ⊓ B
  let E := s.U.val ⊓ actualSectionComplement σ
  let k : D ≤ E := le_inf inf_le_left (inf_le_right.trans inf_le_right)
  let l : D ≤ s.U.val := inf_le_left
  let r : D ≤ B := inf_le_right
  have h := congrArg (openCoefficientRestriction k) s.pole
  rw [map_mul,res_res,res_res,res_res] at h
  have h' : actualPoleRestrict l s.t * actualPoleRestrict r s.f =
      actualPoleRestrict l (1 + s.t * s.a) := h
  have hp := congrArg (i.app D) h'
  rw [map_mul, ← restrict_app i l, ← restrict_app i r, ← restrict_app i l,
    map_add, map_one, map_mul] at hp
  rw [pow_one]
  exact hp

variable {K : Type} [Field K] (q : Z ⟶ Spec (CommRingCat.of K))

set_option maxHeartbeats 1800000 in
-- The affine chart is the full preimage of the original complement and the inverse chart
-- cuts out the mark by the pulled back equation, up to a unit.
/-- The normalized pole produces a map to the projective line with both
coordinate formulas on every test through the original saturated open. -/
theorem exists_projectiveMap (hi : i ⁻¹ᵁ W = ⊤) :
    let U := i ⁻¹ᵁ s.U.val
    let V := i ⁻¹ᵁ (W ⊓ actualSectionComplement σ)
    let t := i.app s.U.val s.t
    let a := i.app s.U.val s.a
    let f := i.app (W ⊓ actualSectionComplement σ) s.f
    let A := Z.basicOpen (1 + t * a)
    ∃ (E : Z ⟶ projectiveLine K) (w : Γ(Z, A)ˣ),
      E ≫ lineStructureMorphism K = q ∧
      E ⁻¹ᵁ (linePolynomialChart K true).opensRange = V ∧ A ⊔ V = ⊤ ∧
      V.ι ≫ E = sectionMorphism (V.ι ≫ q) (V.topIso.inv f) ≫ linePolynomialChart K true ∧
      A.ι ≫ E = sectionMorphism (A.ι ≫ q)
        (A.topIso.inv (actualPoleRestrict (show A ≤ U from Z.basicOpen_le _) t * (w : Γ(Z,A)))) ≫
          linePolynomialChart K false := by
  let B := V (W := W) (σ := σ) i
  obtain ⟨g,hc,⟨w,hw⟩,he⟩ := exists_actualReciprocalPositivePoleCharts
    (poleOpen s i) B (cover_test s i hi) (t' s i) (basic_test s i) 1 (a' s i)
    (f' s i) (pole_test s i)
  rw [pow_one] at hw
  have hb : Z.basicOpen g = A s i ⊓ B := by
    rw [hw, Z.basicOpen_mul, Z.basicOpen_of_isUnit w.isUnit]
    unfold actualPoleRestrict
    rw [Z.basicOpen_res, basic_test]
    have h : A s i ≤ poleOpen s i := Z.basicOpen_le _
    change (A s i ⊓ (poleOpen s i ⊓ B)) ⊓ A s i = A s i ⊓ B
    rw [← inf_assoc, inf_eq_left.mpr h, inf_eq_left.mpr inf_le_left]
  obtain ⟨E,hE,hV,hf,hg⟩ := exists_actualReciprocalProjectiveLineMap_withChart q
    (A s i) B g (f' s i) hc hb he
  rw [hw] at hg
  exact ⟨E,w,hE,hV,hc,hf,hg⟩

end WP.AlgebraicGeometry.MarkedCurves.ActualMarkSimplePole
