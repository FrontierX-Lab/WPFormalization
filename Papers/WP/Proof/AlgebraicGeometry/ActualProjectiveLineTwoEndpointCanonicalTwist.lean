import Papers.WP.Proof.AlgebraicGeometry.ActualProjectiveLineCanonicalLaurentTransition
import Papers.WP.Proof.AlgebraicGeometry.ActualProjectiveLineTwoEndpointIdeal
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineFrameChartCoordinate
import Papers.WP.Proof.AlgebraicGeometry.ActualClosedIdealPrincipalFrameReadout
import Papers.WP.Proof.AlgebraicGeometry.ActualStablePoleAffineEquations
import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiGluedLineChangeOfFrame
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneSectionGluing
import Mathlib.Tactic.Ring

/-! The actual logarithmic canonical line at the original projective line's two endpoints. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace KaehlerDifferential
open WP.AlgebraicGeometry WP.AlgebraicGeometry.ProjectiveH1 WP.Geometry.SectionConormal
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.ProjectiveLineSpecialPoints
open scoped WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents

namespace WP.AlgebraicGeometry.MarkedCurves

variable (K : Type) [Field K]

private abbrev P := projectiveLine K
private abbrev F (b : Bool) := actualProjectiveLineCotangentChart K b
private abbrev O (b : Bool) := (F K b).originalOpen
private abbrev c (b : Bool) := (F K b).toOriginal
private abbrev pair (i j : Bool) := O K i ⊓ O K j

local instance : (P K).IsSeparated := by
  let := WP.Geometry.ProjectiveLineRigidity.lineStructure_proper K
  constructor
  rw [← terminal.comp_from (lineStructureMorphism K)]
  infer_instance

private abbrev hO (b : Bool) := (F K b).originalOpen_isAffine
private abbrev hPair (i j : Bool) := (hO K i).inf (hO K j)
private abbrev endpointRestriction {U V : (P K).Opens} (h : V ≤ U) :=
  ((P K).presheaf.map (homOfLE h).op).hom
private abbrev r (b : Bool) : Γ(P K, O K b) := (F K b).actualAffineFrameChartCoordinate Polynomial.X

private theorem endpointRestriction_comp {U V W : (P K).Opens} (h : V ≤ U) (k : W ≤ V)
    (z : Γ(P K, U)) :
    endpointRestriction K k (endpointRestriction K h z) = endpointRestriction K (k.trans h) z := by
  change (P K).presheaf.map (homOfLE k).op ((P K).presheaf.map (homOfLE h).op z) = _
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

private theorem endpointRestriction_self {U : (P K).Opens} (z : Γ(P K, U)) :
    endpointRestriction K (le_refl U) z = z := by
  change (P K).presheaf.map (𝟙 (op U)) z = z
  exact ConcreteCategory.congr_hom ((P K).presheaf.map_id (op U)) z

private theorem regular_coordinate (b : Bool) : r K b ∈ nonZeroDivisorsRight Γ(P K, O K b) := by
  apply (F K b).actualAffineFrameChartCoordinate_regular
  cases b
  all_goals
    intro t ht
    let p : Polynomial K := t
    have hp : p * (Polynomial.X : Polynomial K) = 0 := ht
    exact (mul_eq_zero.mp hp).resolve_right Polynomial.X_ne_zero

variable {D : Scheme.{0}} [IsReduced D] (d : D ⟶ P K) [IsClosedImmersion d]

private abbrev EndpointRange :=
  Set.range d = Set.range (affinePoint K 0) ∪ Set.range (infinityPoint K)

private theorem principal (hD : EndpointRange K d) (b : Bool) :
    d.ker.ideal ⟨O K b, hO K b⟩ = Ideal.span {r K b} := by
  apply (actualAffinePrincipalIdeal_on_image d.ker (c K b) (O K b) (hO K b)
    (c K b).image_top_eq_opensRange.symm (c K b).preimage_opensRange.ge (r K b)).mp
  rw [(F K b).actualAffineFrameChartCoordinate_appLE]
  exact actualProjectiveLineTwoEndpointIdeal_top K d hD b

/-- The actual two-endpoint ideal is locally principal and regular on the original line. -/
theorem actualProjectiveLineTwoEndpointIdeal_effectiveCartier (hD : EndpointRange K d)
    (x : P K) :
    ∃ (U : (P K).affineOpens) (t : Γ(P K, U.val)),
      x ∈ U.val ∧ d.ker.ideal U = Ideal.span {t} ∧ t ∈ nonZeroDivisorsRight Γ(P K, U.val) := by
  have hCover : iSup (O K) = ⊤ := (lineTwoChartCover K).iSup_opensRange
  have hx : x ∈ iSup (O K) := by rw [hCover]; exact Set.mem_univ x
  obtain ⟨b, hb⟩ := Opens.mem_iSup.mp hx
  exact ⟨⟨O K b, hO K b⟩, r K b, hb, principal K d hD b, regular_coordinate K b⟩

/-- The actual endpoint ideal has a unit frame in each original polynomial chart. -/
def actualProjectiveLineTwoEndpointIdealFrame (hD : EndpointRange K d) (b : Bool) :
    (ideal d).over (O K b) ≅ SheafOfModules.unit ((P K).ringCatSheaf.over (O K b)) :=
  actualOpenFrame_ofScheme ((closedImmersionIdeal_frame_from_regularGenerator d
    ⟨O K b, hO K b⟩ (r K b) (principal K d hD b) (regular_coordinate K b)).some)

private theorem coordinates_reciprocal {W : (P K).Opens} (h₁ : W ≤ O K true) (h₀ : W ≤ O K false) :
    endpointRestriction K h₁ (r K true) * endpointRestriction K h₀ (r K false) = 1 := by
  have h : endpointRestriction K inf_le_left (r K true) *
      endpointRestriction K inf_le_right (r K false) = (1 : Γ(P K, pair K true false)) := by
    apply actualProjectiveLineCanonicalLaurentReadout_injective K
    rw [map_mul, map_one]
    have hs (b : Bool) (i : pair K true false ≤ O K b) :
        actualProjectiveLineCanonicalLaurentReadout K (endpointRestriction K i (r K b)) =
          LaurentPolynomial.T (if b then 1 else -1) := by
      change actualProjectiveLineCanonicalLaurentReadout K
        ((P K).presheaf.map (homOfLE i).op (r K b)) = _
      rw [(F K b).actualAffineFrameChartCoordinate_restrict (hPair K true false) i]
      exact actualProjectiveLineCanonicalLaurentReadout_coordinate K b i
    rw [hs true, hs false, ← LaurentPolynomial.T_add]
    exact LaurentPolynomial.T_zero
  have hw := congrArg (endpointRestriction K (le_inf h₁ h₀)) h
  simpa only [map_mul, endpointRestriction_comp, map_one] using hw

private abbrev C (i j : Bool) := actualCanonicalModuleIndexedTransition (F K) i j

private theorem derivative_coordinate_coeff (i : Bool) {W : (P K).Opens}
    (hW : IsAffineOpen W) (hi : W ≤ O K i) :
    (F K i).overlapDifferentialCoefficient hW hi (endpointRestriction K hi (r K i)) = 1 := by
  let := (F K i).ground
  let := actualAffineMapAlgebra ((F K i).fromAffineOpen hW hi)
  let t : (F K i).ring := Polynomial.X
  change (F K i).overlapDifferentialCoefficient hW hi
    ((P K).presheaf.map (homOfLE hi).op (r K i)) = _
  rw [(F K i).actualAffineFrameChartCoordinate_restrict hW hi]
  change (F K i).overlapDifferentialCoefficient hW hi (algebraMap (F K i).ring Γ(P K, W) t) = 1
  rw [ActualRelativeCanonicalModuleFrame.overlapDifferentialCoefficient_algebraMap]
  have ht : (F K i).line.fundamental (KaehlerDifferential.D K (F K i).ring t) =
      (F K i).frame 1 :=
    (actualProjectiveLineCotangentChart_frame_one K i).symm
  rw [ht, LinearEquiv.symm_apply_apply, map_one]

private theorem canonical_reciprocal (i j : Bool)
    (ht : endpointRestriction K inf_le_left (r K i) * endpointRestriction K inf_le_right (r K j) =
      (1 : Γ(P K, pair K i j))) :
    C K i j = -((endpointRestriction K inf_le_right (r K j) : Γ(P K, pair K i j)) ^ 2) := by
  let x : Γ(P K, pair K i j) := endpointRestriction K inf_le_left (r K i)
  let y : Γ(P K, pair K i j) := endpointRestriction K inf_le_right (r K j)
  let u : Γ(P K, pair K i j)ˣ := ⟨x, y, ht, (mul_comm y x).trans ht⟩
  have hInv := (F K i).overlapDifferentialCoefficient_inv (hPair K i j) inf_le_left u
  change (F K i).overlapDifferentialCoefficient (hPair K i j) inf_le_left y =
    -y ^ 2 * (F K i).overlapDifferentialCoefficient (hPair K i j) inf_le_left x at hInv
  rw [derivative_coordinate_coeff K i, mul_one] at hInv
  have h := (F K j).overlapDifferentialCoefficient_change (F K i) (hPair K i j)
    inf_le_right inf_le_left y
  change _ = C K i j * _ at h
  rw [derivative_coordinate_coeff K j, mul_one] at h
  exact h.symm.trans hInv

private theorem change_scalar {A : Type} [CommRing A] {x y a b u v s t : A}
    (hxy : x * y = 1) (hI : x * a * u = y * b) (hC : v = -(y ^ 2)) (hS : s = -t) :
    (s * a) * u = v * (t * b) := by
  have h : a * u = y ^ 2 * b := calc
    _ = (x * y) * (a * u) := by rw [hxy, one_mul]
    _ = y * (x * a * u) := by ac_rfl
    _ = y * (y * b) := by rw [hI]
    _ = _ := by ring
  rw [hC, hS, mul_assoc, h]
  ring

private abbrev I (M : (P K).Modules)
    (G : ∀ b, M.over (O K b) ≅ SheafOfModules.unit ((P K).ringCatSheaf.over (O K b)))
    (i j : Bool) : Γ(P K, pair K i j) := actualOpenFrameTransition (O K) G i j

private theorem frame_diagonal {M : (P K).Modules}
    (G : ∀ b, M.over (O K b) ≅ SheafOfModules.unit ((P K).ringCatSheaf.over (O K b)))
    (i : Bool) : I K M G i i = 1 := by
  let h : O K i ≤ pair K i i := le_inf le_rfl le_rfl
  have h₀ : endpointRestriction K h (I K M G i i) = 1 :=
    actualOpenFrameTransition_diagonal (O K) G i
  have h₁ := congrArg (endpointRestriction K (inf_le_left : pair K i i ≤ O K i)) h₀
  simpa only [endpointRestriction_comp, endpointRestriction_self, map_one] using h₁

private abbrev sign (b : Bool) : Γ(P K, O K b)ˣ := if b then -1 else 1

set_option maxRecDepth 3500 in
set_option maxHeartbeats 2400000 in
-- Recover the same ideal and canonical line by the literal original chart overlap coefficients.
/-- The actual ideal of the two original endpoints is the actual canonical line. -/
def actualProjectiveLineTwoEndpointIdealCanonicalIso (hD : EndpointRange K d) :
    ideal d ≅ actualCanonicalModuleIndexedLine (F K) := by
  choose G a ha using fun b : Bool => exists_actualClosedIdealPrincipalFrameReadout
    d ⟨O K b, hO K b⟩ (r K b) (principal K d hD b) (regular_coordinate K b)
  let scales (b : Bool) : Γ(P K, O K b)ˣ := sign K b * a b
  have hCover : iSup (O K) = ⊤ := (lineTwoChartCover K).iSup_opensRange
  refine actualRankOneCoordinatesIso (O K) G hCover ≪≫
    actualZariskiGluedLineChangeOfFrame (O K) (I K (ideal d) G) (C K) scales ?_
  intro i j
  change endpointRestriction K inf_le_left (scales i : Γ(P K, O K i)) * I K (ideal d) G i j =
    C K i j * endpointRestriction K inf_le_right (scales j : Γ(P K, O K j))
  by_cases h : i = j
  · subst j
    have hC : C K i i = 1 :=
      congrArg Units.val ((F K i).transition_refl (hPair K i i) inf_le_left)
    rw [frame_diagonal, hC, mul_one, one_mul]
  · let W := pair K i j
    let l : W ≤ O K i := inf_le_left
    let r' : W ≤ O K j := inf_le_right
    let s : Γ(ideal d, W) := (actualOpenFrameSections (G j) r').symm 1
    have hs : actualOpenFrameSections (G j) r' s = 1 :=
      (actualOpenFrameSections (G j) r').apply_symm_apply 1
    have hEq := actualOpenFrameTransition_sections (O K) G l r' s
    change actualOpenFrameSections (G i) l s =
      endpointRestriction K (le_refl W) (I K (ideal d) G i j) * _ at hEq
    rw [hs, endpointRestriction_self, mul_one] at hEq
    have hI := (ha i W l s).symm.trans (ha j W r' s)
    rw [hEq, hs, mul_one, map_mul, map_mul] at hI
    have hxy : endpointRestriction K l (r K i) * endpointRestriction K r' (r K j) = 1 := by
      cases i <;> cases j
      · exact (h rfl).elim
      · exact (mul_comm _ _).trans (coordinates_reciprocal K r' l)
      · exact coordinates_reciprocal K l r'
      · exact (h rfl).elim
    have hS : endpointRestriction K l (sign K i : Γ(P K, O K i)) =
        -endpointRestriction K r' (sign K j : Γ(P K, O K j)) := by
      cases i <;> cases j
      · exact (h rfl).elim
      · change endpointRestriction K l 1 = -endpointRestriction K r' (-1)
        simp only [map_neg, map_one, neg_neg]
      · change endpointRestriction K l (-1) = -endpointRestriction K r' 1
        simp only [map_neg, map_one]
      · exact (h rfl).elim
    change endpointRestriction K l _ * _ = _ * endpointRestriction K r' _
    simp only [scales, Units.val_mul, map_mul]
    exact change_scalar hxy hI (canonical_reciprocal K i j hxy) hS

end WP.AlgebraicGeometry.MarkedCurves
