import Papers.WP.Proof.AlgebraicGeometry.ActualProjectionSimplePoleOverlap
import Papers.WP.Proof.AlgebraicGeometry.ActualTwoOpenCechObstructionRefinement
import Papers.WP.Proof.AlgebraicGeometry.ActualProjectionRepeatedCech
import Papers.WP.Proof.AlgebraicGeometry.ActualProjectionPoleRefinement
import Papers.WP.Proof.AlgebraicGeometry.ActualDenseOpenLineComparisonGluing
import Papers.WP.Proof.AlgebraicGeometry.ActualExclusivePoleCech
import Papers.WP.Proof.AlgebraicGeometry.ActualProjectionPoleSupportAndResidues

/-! Local numerators of the two-chart pole representative on a refinement. -/

noncomputable section

namespace WP.AlgebraicGeometry.MarkedCurves

section ProjectionPoleCocycleNumerators

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open _root_.AlgebraicGeometry CategoryTheory Opposite
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.CurveGenus

variable {X : Scheme.{0}} (O : Bool → X.Opens)
  (d x : ∀ b, Γ(X, O b)) (w : Γ(X, O false ⊓ O true))

private abbrev W := O false ⊓ O true
private abbrev overlap (t : Γ(X, W O)) :=
  actualPoleRestrict inf_le_left (d false) * actualPoleRestrict inf_le_right (d true) * t =
    actualPoleRestrict inf_le_right (d true) * actualPoleRestrict inf_le_left (x false) -
      actualPoleRestrict inf_le_left (d false) * actualPoleRestrict inf_le_right (x true)

/-- The two original denominator equations imply the comparison with both factors cleared. -/
theorem actualProjectionPole_overlap_of_transition (u : Γ(X, W O))
    (hd : actualPoleRestrict inf_le_left (d false) =
      u * actualPoleRestrict inf_le_right (d true))
    (hw : actualPoleRestrict inf_le_left (d false) * w =
      actualPoleRestrict inf_le_left (x false) - u * actualPoleRestrict inf_le_right (x true)) :
    overlap O d x w := by
  unfold overlap
  rw [mul_comm (actualPoleRestrict _ (d false)), mul_assoc, hw, hd]
  ring

private theorem polePair {Z : X.Opens} (i j : Bool) (hi : Z ≤ O i) (hj : Z ≤ O j)
    (h : overlap O d x w) (z : Γ(X, Z)) (hs : i = j → z = 0)
    (h01 : ∀ a : i = false, ∀ b : j = true,
      z = -actualPoleRestrict (le_inf (a ▸ hi) (b ▸ hj)) w)
    (h10 : ∀ a : i = true, ∀ b : j = false,
      z = actualPoleRestrict (le_inf (b ▸ hj) (a ▸ hi)) w) :
    actualPoleRestrict hi (d i) * actualPoleRestrict hj (d j) * z =
      actualPoleRestrict hi (d i) * actualPoleRestrict hj (x j) -
      actualPoleRestrict hj (d j) * actualPoleRestrict hi (x i) := by
  have hres (hZ : Z ≤ W O) := congrArg (actualPoleRestrict hZ) (show _ = _ from h)
  cases i <;> cases j
  · rw [hs rfl, mul_zero, sub_self]
  · have e := hres (le_inf hi hj)
    simp only [map_mul, map_sub, actualPoleRestrict_comp] at e
    rw [h01 rfl rfl, mul_neg, e, neg_sub]
  · have e := hres (le_inf hj hi)
    simp only [map_mul, map_sub, actualPoleRestrict_comp] at e
    rw [h10 rfl rfl, mul_comm (actualPoleRestrict hi _), e]
  · rw [hs rfl, mul_zero, sub_self]

variable {K : Type} [Field K] (q : X ⟶ Spec (CommRingCat.of K))
  {m : ℕ} (V : Fin m → X.Opens) (l : Fin m → Bool) (hV : ∀ i, V i ≤ O (l i))

private abbrev M := affineGroundStructureModuleSheaf q
private abbrev T := actualTwoOpenRefinementCocycle (M q) O V l hV

/-- Restrict one numerator family to the actual labelled opens. -/
def actualProjectionPoleNumerators (i : Fin m) : Γ(X, V i) :=
  actualPoleRestrict (hV i) (x (l i))

/-- A full pair cocycle is represented by the indicated local numerators with
the indicated denominators, with the same sign convention as the two-open cocycle. -/
def ActualPolePairEquations (a b : ∀ i, Γ(X, V i))
    (t : openCoverOneCocycleSubmodule (M q) V) : Prop :=
  ∀ i j, actualPoleRestrict inf_le_left (a i) * actualPoleRestrict inf_le_right (a j) *
      (show Γ(X, V i ⊓ V j) from t.val i j) =
    actualPoleRestrict inf_le_left (a i) * actualPoleRestrict inf_le_right (b j) -
      actualPoleRestrict inf_le_right (a j) * actualPoleRestrict inf_le_left (b i)

/-- Read the actual two-open signs on every pair, including repeated opens. -/
theorem actualProjectionPoleNumerators_equations (h : overlap O d x w) :
    ActualPolePairEquations q V (actualProjectionPoleNumerators O d V l hV)
      (actualProjectionPoleNumerators O x V l hV) (T O q V l hV w) := by
  intro i j
  simp only [actualProjectionPoleNumerators, actualPoleRestrict_comp]
  exact polePair O d x w (l i) (l j) (inf_le_left.trans (hV i))
    (inf_le_right.trans (hV j)) h (show Γ(X, V i ⊓ V j) from (T O q V l hV w).val i j)
    (actualTwoOpenRefinementCocycle_apply_of_same (M q) O V l hV i j w)
    (actualTwoOpenRefinementCocycle_apply_of_false_true (M q) O V l hV i j w)
    (actualTwoOpenRefinementCocycle_apply_of_true_false (M q) O V l hV i j w)

private theorem residue_cancel {R : Type} [CommRing R]
    {a b u v x y p r s t : R} (ha : IsRegular a) (hb : IsRegular b)
    (hs : a * b * s = a * v - b * u) (ht : a * b * t = a * y - b * x)
    (hu : x - u = a * p) (hv : y - v = b * r) : s - t = p - r := by
  apply (ha.mul hb).left
  change a * b * (s - t) = a * b * (p - r)
  rw [mul_sub, hs, ht]
  calc
    _ = b * (x - u) - a * (y - v) := by ring
    _ = _ := by rw [hu, hv]; ring

set_option maxHeartbeats 1100000 in
-- Restrict the two local residue equalities to the same actual intersection.
/-- Congruent numerators give the same Čech class. The correcting degree-zero
cochain consists of the original local quotients. -/
theorem actualPolePairEquations_boundary
    (a b c : ∀ i, Γ(X, V i)) (s t : openCoverOneCocycleSubmodule (M q) V)
    (hs : ActualPolePairEquations q V a b s) (ht : ActualPolePairEquations q V a c t)
    (hreg : ∀ i j, IsRegular (actualPoleRestrict
      (show V i ⊓ V j ≤ V i from inf_le_left) (a i)))
    (hdiv : ∀ i, a i ∣ c i - b i) :
    ∃ z : ∀ i, (M q).obj.obj (op (V i)),
      s - t = openCoverZeroLinearDifferential (M q) V z := by
  choose z hz using hdiv
  refine ⟨fun i => z i, ?_⟩
  apply Subtype.ext
  funext i j
  have hr : IsRegular (actualPoleRestrict (show V i ⊓ V j ≤ V j from inf_le_right) (a j)) := by
    have aux (U : X.Opens) (h : U = V j ⊓ V i) (hU : U ≤ V j) :
        IsRegular (actualPoleRestrict hU (a j)) := by
      subst U
      exact hreg j i
    exact aux _ (inf_comm _ _) _
  have hres (k : Fin m) (h : V i ⊓ V j ≤ V k) := congrArg (actualPoleRestrict h) (hz k)
  have hi := hres i inf_le_left
  have hj := hres j inf_le_right
  rw [map_sub, map_mul] at hi hj
  exact residue_cancel (R := Γ(X, V i ⊓ V j)) (hreg i j) hr (hs i j) (ht i j) hi hj

end ProjectionPoleCocycleNumerators

section ProjectionPoleRepeatedDetection

/-! Test the geometric pole basis on the original cover, even when neither chart descends. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open _root_.AlgebraicGeometry CategoryTheory Module Opposite
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.CurveGenus

variable {K : Type} [Field K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K))
  (f : X ⟶ projectiveLine K) [IsFinite f] {m : ℕ} (U : Fin m → X.Opens)

private abbrev O (i : Bool) := f ⁻¹ᵁ (linePolynomialChart K i).opensRange
private abbrev W₂ := actualProjectionRepeatedCover U (O f)
private abbrev M₂ := affineGroundStructureModuleSheaf q
private abbrev C := actualFiniteOrderedCechComplex (M₂ q) U
private abbrev B := LinearMap.range ((C q U).d 0 1).hom
private abbrev repeated :=
  actualPairCocycleRefinement (M₂ q) U (W₂ f U) (actualProjectionRepeatedVertex m)
    (fun _ => inf_le_left)
private abbrev comparison :=
  actualTwoOpenRefinementCocycle (M₂ q) (O f) (W₂ f U) (actualProjectionRepeatedLabel m)
    (fun _ => inf_le_right)

set_option maxHeartbeats 1500000 in
-- Restrict the original cycles and retain the chosen cochain representatives of the differences.
/-- Checking the basis columns on the intersections with both projection charts
suffices for independence on the given cover. No labelling of that cover is required. -/
theorem actualProjectionPoleBasis_detects_on_any_cover
    (hU : iSup U = ⊤) {ι V : Type} [AddCommGroup V] [Module K V] (a : Basis ι K V)
    (b : Basis ι K (nativeStructureCohomology q 1))
    (w : ι → (M₂ q).obj.obj (op (O f false ⊓ O f true)))
    (hw : ∀ i, actualProjectionOverlapNativeClass q f (w i) = b i)
    (t : V →ₗ[K] (C q U).X 1) (hc : ∀ v, ((C q U).d 1 2).hom (t v) = 0)
    (ht : ∀ i, ∃ z : ∀ j, (M₂ q).obj.obj (op (W₂ f U j)),
      repeated q f U ((actualFiniteOrderedCechOneCyclesEquiv (M₂ q) U).symm
        ⟨t (a i), hc (a i)⟩) - comparison q f U (w i) =
          openCoverZeroLinearDifferential (M₂ q) (W₂ f U) z) :
    ∀ v, t v ∈ B q U → v = 0 := by
  let Z := LinearMap.ker ((C q U).d 1 2).hom
  let Z' := LinearMap.ker ((C q (W₂ f U)).d 1 2).hom
  let old := t.codRestrict Z hc
  let r := actualOrderedOneCycleRefinement (M₂ q) U (W₂ f U)
    (actualProjectionRepeatedVertex m) (fun _ => inf_le_left)
  let t' := Z'.subtype.comp (r.comp old)
  intro v hv
  refine actualProjectionPoleBasis_detects_on_refinement q f (W₂ f U)
    (actualProjectionRepeatedLabel m) (fun _ => inf_le_right)
    (actualProjectionRepeatedCover_label U hU (O f)) a b w hw t' ?_ v ?_
  · intro i
    obtain ⟨z, hz⟩ := ht i
    have h := (actualFiniteOrderedCechOneCyclesEquiv_mem_boundary_iff
      (M₂ q) (W₂ f U) _).mpr ⟨z, hz.symm⟩
    rw [map_sub] at h
    exact h
  · exact actualOrderedOneCycleRefinement_mem_boundary (M₂ q) U (W₂ f U)
      (actualProjectionRepeatedVertex m) (fun _ => inf_le_left) (old v) hv

end ProjectionPoleRepeatedDetection

section ProjectionExclusivePoleBoundary

/-! Comparison of the exclusive pole cover with a refinement carrying the numerator equations. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open _root_.AlgebraicGeometry CategoryTheory Opposite
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.CurveGenus

private theorem numerator_difference {A : Type} [CommRing A] {a b x y p r u v z : A}
    (ha : IsUnit a) (hb : IsUnit b) (h : a * b * z = a * y - b * x)
    (hx : x = a * (p + u)) (hy : y = b * (r + v)) :
    r - p - z = u - v := by
  apply (ha.mul hb).mul_right_inj.mp
  rw [mul_sub, h, hx, hy]
  ring

variable {X : Scheme.{0}} {K : Type} [Field K] (q : X ⟶ Spec (CommRingCat.of K))
  {m n : ℕ} (U : Fin m → X.Opens) (B : X.Opens)
  (hOff : ∀ i j, i ≠ j → U i ⊓ U j ≤ B)
  (V : Fin n → X.Opens) (r : Fin n → Fin m) (hr : ∀ i, V i ≤ U (r i))

private abbrev M₃ := affineGroundStructureModuleSheaf q
private abbrev P := ActualExclusivePoleParts (M₃ q) U B
private abbrev E := actualExclusivePoleCocycle (M₃ q) U B hOff
private abbrev R := actualPairCocycleRefinement (M₃ q) U V r hr

/-- A principal part agrees with a numerator modulo the denominator if the
difference of the fractions extends regularly across the excluded points. -/
def ActualExclusivePoleMatchesNumerators (d x : ∀ i, Γ(X, V i)) (z : P q U B) : Prop :=
  ∀ i, ∃ u : Γ(X, V i),
    actualPoleRestrict (show V i ⊓ B ≤ V i from inf_le_left) (x i) =
      actualPoleRestrict inf_le_left (d i) *
        (actualPoleRestrict (le_inf (inf_le_left.trans (hr i)) inf_le_right)
          (show Γ(X, U (r i) ⊓ B) from z (r i)) + actualPoleRestrict inf_le_left u)

private theorem poleUnit {V W : X.Opens} {a : Γ(X, V)} (h : W ≤ V)
    (ha : W ≤ X.basicOpen a) : IsUnit (actualPoleRestrict h a) := by
  rw [← actualPoleRestrict_comp ha (X.basicOpen_le a)]
  exact (X.toRingedSpace.isUnit_res_basicOpen a).map (actualPoleRestrict ha).hom

set_option maxHeartbeats 1900000 in
-- The equations are compared on the dense complement, including pairs with the same old index.
/-- Local principal-part agreement implies the actual boundary equality on the repeated
cover. The test only uses invertible denominators away from the original poles. -/
theorem actualExclusivePoleCocycle_refinement_boundary
    [IsReduced X] [QuasiCompact B.ι] (hDense : Dense (B : Set X))
    (d x : ∀ i, Γ(X, V i)) (z : P q U B)
    (t : openCoverOneCocycleSubmodule (M₃ q) V)
    (ht : ActualPolePairEquations q V d x t)
    (hd : ∀ i, V i ⊓ B ≤ X.basicOpen (d i))
    (hx : ActualExclusivePoleMatchesNumerators q U B V r hr d x z) :
    ∃ u : ∀ i, (M₃ q).obj.obj (op (V i)),
      R q U V r hr (E q U B hOff z) - t = openCoverZeroLinearDifferential (M₃ q) V u := by
  choose u hu using hx
  refine ⟨fun i => u i, ?_⟩
  apply Subtype.ext
  funext i j
  let W := B ⊓ (V i ⊓ V j)
  have h : W ≤ V i ⊓ V j := inf_le_right
  have hi : W ≤ V i := h.trans inf_le_left
  have hj : W ≤ V j := h.trans inf_le_right
  have hb : W ≤ B := inf_le_left
  apply actualDenseOpenStructureRestriction_injective B hDense (V i ⊓ V j)
  change actualPoleRestrict h
      (actualPoleRestrict (inf_le_inf (hr i) (hr j))
        (show Γ(X, U (r i) ⊓ U (r j)) from (E q U B hOff z).val (r i) (r j)) -
        (show Γ(X, V i ⊓ V j) from t.val i j)) =
    actualPoleRestrict h (actualPoleRestrict inf_le_left (u i) -
      actualPoleRestrict inf_le_right (u j))
  rw [map_sub, map_sub, actualPoleRestrict_comp, actualPoleRestrict_comp,
    actualPoleRestrict_comp]
  have he := actualExclusivePoleCocycle_restrict (M₃ q) U B hOff z (r i) (r j)
    (hi.trans (hr i)) (hj.trans (hr j)) hb
  have he' : actualPoleRestrict (le_inf (hi.trans (hr i)) (hj.trans (hr j)))
      (show Γ(X, U (r i) ⊓ U (r j)) from (E q U B hOff z).val (r i) (r j)) =
    actualPoleRestrict (le_inf (hj.trans (hr j)) hb)
      (show Γ(X, U (r j) ⊓ B) from z (r j)) -
    actualPoleRestrict (le_inf (hi.trans (hr i)) hb)
      (show Γ(X, U (r i) ⊓ B) from z (r i)) := he
  rw [he']
  have hm := congrArg (actualPoleRestrict h) (ht i j)
  have hxi := congrArg (actualPoleRestrict (le_inf hi hb)) (hu i)
  have hxj := congrArg (actualPoleRestrict (le_inf hj hb)) (hu j)
  simp only [map_mul, map_sub, actualPoleRestrict_comp] at hm
  simp only [map_mul, map_add, actualPoleRestrict_comp] at hxi hxj
  exact numerator_difference (poleUnit hi ((le_inf hi hb).trans (hd i)))
    (poleUnit hj ((le_inf hj hb).trans (hd j))) hm hxi hxj

end ProjectionExclusivePoleBoundary

section ProjectionExclusivePoleBasis

/-! Testing principal parts against the original projection after repeating an arbitrary cover. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open _root_.AlgebraicGeometry CategoryTheory Module Opposite
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.CurveGenus

variable {K : Type} [Field K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K))
  (f : X ⟶ projectiveLine K) {m g : ℕ} (U : Fin m → X.Opens)
  (B : X.Opens) (hOff : ∀ i j, i ≠ j → U i ⊓ U j ≤ B)

private abbrev M₄ := affineGroundStructureModuleSheaf q
private abbrev P₄ := ActualExclusivePoleParts (M₄ q) U B
private abbrev C₄ := actualFiniteOrderedCechComplex (M₄ q) U
private abbrev O₄ (b : Bool) := f ⁻¹ᵁ (linePolynomialChart K b).opensRange
private abbrev W₄ := actualProjectionRepeatedCover U (O₄ f)
private abbrev onCharts (x : ∀ b, Γ(X, O₄ f b)) :=
  actualProjectionPoleNumerators (O₄ f) x (W₄ f U) (actualProjectionRepeatedLabel m)
    (fun _ => inf_le_right)

/-- A prescribed principal part and the two chart numerators have the same residues
on the original punctured opens cut by the two charts of the finite projection. -/
def ActualProjectionPoleResiduesMatch (d x : ∀ b, Γ(X, O₄ f b)) (z : P₄ q U B) : Prop :=
  ActualExclusivePoleMatchesNumerators q U B (W₄ f U) (actualProjectionRepeatedVertex m)
    (fun _ => inf_le_left) (onCharts f U d) (onCharts f U x) z

/-- The full ordered cocycle, still before taking the boundary quotient. -/
def actualProjectionPoleCombination (z : Fin g → P₄ q U B) :
    (Fin g → K) →ₗ[K] (C₄ q U).X 1 :=
  (LinearMap.ker ((C₄ q U).d 1 2).hom).subtype.comp
    ((actualExclusivePoleOrderedCycle (M₄ q) U B hOff).comp
      ((Pi.basisFun K (Fin g)).constr K z))

theorem actualProjectionPoleCombination_basis (z : Fin g → P₄ q U B) (i : Fin g) :
    actualProjectionPoleCombination q U B hOff z (Pi.basisFun K (Fin g) i) =
      (actualExclusivePoleOrderedCycle (M₄ q) U B hOff (z i)).val := by
  simp only [actualProjectionPoleCombination, LinearMap.comp_apply, Basis.constr_basis]
  rfl

private theorem onCharts_unit (d : ∀ b, Γ(X, O₄ f b))
    (hd : ∀ b, O₄ f b ⊓ B ≤ X.basicOpen (d b)) (i : Fin (Fintype.card (Fin m × Bool))) :
    W₄ f U i ⊓ B ≤ X.basicOpen (onCharts f U d i) := by
  let b := actualProjectionRepeatedLabel m i
  have h : W₄ f U i ≤ O₄ f b := inf_le_right
  change W₄ f U i ⊓ B ≤ X.basicOpen (actualPoleRestrict h (d b))
  rw [show X.basicOpen (actualPoleRestrict h (d b)) = _ from X.basicOpen_res _ _]
  exact le_inf inf_le_left ((inf_le_inf_right _ h).trans (hd b))

set_option maxHeartbeats 2200000 in
-- The refinement and the original ordered complex have distinct finite index types.
/-- Matching the local fractions on the actual geometric fibre certifies independence
modulo the boundaries of the original cover. The projection need only exist here. -/
theorem actualProjectionPoleCombination_detects [IsFinite f] [IsReduced X] [QuasiCompact B.ι]
    (hU : iSup U = ⊤) (hDense : Dense (B : Set X))
    (b : Basis (Fin g) K (nativeStructureCohomology q 1))
    (w : Fin g → Γ(X, O₄ f false ⊓ O₄ f true))
    (hw : ∀ i, actualProjectionOverlapNativeClass q f (w i) = b i)
    (u : Γ(X, O₄ f false ⊓ O₄ f true)) (d : ∀ l, Γ(X, O₄ f l))
    (htrans : actualPoleRestrict inf_le_left (d false) =
      u * actualPoleRestrict inf_le_right (d true))
    (hd : ∀ l, O₄ f l ⊓ B ≤ X.basicOpen (d l))
    (x : Fin g → ∀ l, Γ(X, O₄ f l))
    (hx : ∀ i, actualPoleRestrict inf_le_left (d false) * w i =
      actualPoleRestrict inf_le_left (x i false) - u * actualPoleRestrict inf_le_right (x i true))
    (z : Fin g → P₄ q U B) (hz : ∀ i, ActualProjectionPoleResiduesMatch q f U B d (x i) (z i)) :
    ∀ v, actualProjectionPoleCombination q U B hOff z v ∈
      LinearMap.range ((C₄ q U).d 0 1).hom → v = 0 := by
  let a := Pi.basisFun K (Fin g)
  let E := actualFiniteOrderedCechOneCyclesEquiv (M₄ q) U
  let c := actualProjectionPoleCombination q U B hOff z
  have hc (v) : ((C₄ q U).d 1 2).hom (c v) = 0 :=
    (actualExclusivePoleOrderedCycle (M₄ q) U B hOff (a.constr K z v)).property
  refine actualProjectionPoleBasis_detects_on_any_cover q f U hU a b w hw c hc ?_
  intro i
  have hcycle : E.symm ⟨c (a i), hc (a i)⟩ = actualExclusivePoleCocycle (M₄ q) U B hOff (z i) := by
    apply E.symm_apply_eq.mpr
    exact Subtype.ext (actualProjectionPoleCombination_basis q U B hOff z i)
  rw [hcycle]
  have he := actualProjectionPole_overlap_of_transition (O₄ f) d (x i) (w i) u htrans (hx i)
  have ht := actualProjectionPoleNumerators_equations (O₄ f) d (x i) (w i) q (W₄ f U)
    (actualProjectionRepeatedLabel m) (fun _ => inf_le_right) he
  exact actualExclusivePoleCocycle_refinement_boundary q U B hOff (W₄ f U)
    (actualProjectionRepeatedVertex m) (fun _ => inf_le_left) hDense (onCharts f U d)
    (onCharts f U (x i)) (z i) _ ht (onCharts_unit f U B d hd) (hz i)

end ProjectionExclusivePoleBasis

section ProjectionPoleResidueRows

/-! The simple residues of the first chart suffice for both charts of the finite map. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open _root_.AlgebraicGeometry CategoryTheory Opposite
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.CurveGenus

variable {K : Type} [Field K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K))
  (f : X ⟶ projectiveLine K) {m : ℕ} (U : Fin m → X.Opens) (B : X.Opens)

private abbrev M₅ := affineGroundStructureModuleSheaf q
private abbrev P₅ := ActualExclusivePoleParts (M₅ q) U B
private abbrev O₅ (l : Bool) := f ⁻¹ᵁ (linePolynomialChart K l).opensRange

private theorem local_divisibility {A V : X.Opens} {t : Γ(X, V)} {d : Γ(X, A)}
    (h : IsAffineOpen (V ⊓ A)) (ht : X.basicOpen t = V ⊓ B)
    (hd : A ⊓ B ≤ X.basicOpen d)
    (hr : (Ideal.span {actualPoleRestrict (show V ⊓ A ≤ A from inf_le_right) d}).IsRadical) :
    actualPoleRestrict (show V ⊓ A ≤ A from inf_le_right) d ∣ actualPoleRestrict inf_le_left t := by
  rw [← Ideal.mem_span_singleton, ← Ideal.radical_eq_iff.mpr hr,
    ← PrimeSpectrum.basicOpen_le_basicOpen_iff,
    ← h.fromSpec_preimage_basicOpen, ← h.fromSpec_preimage_basicOpen]
  apply h.fromSpec.preimage_mono
  change X.basicOpen (X.presheaf.map (homOfLE inf_le_left).op t) ≤
    X.basicOpen (X.presheaf.map (homOfLE inf_le_right).op d)
  rw [X.basicOpen_res, X.basicOpen_res, ht]
  exact le_inf inf_le_left ((le_inf (inf_le_left.trans inf_le_right)
    (inf_le_right.trans inf_le_right)).trans hd)

set_option maxHeartbeats 2000000 in
-- Keep the two labels on each old vertex, including a vertex missing the pole locus.
/-- The actual reduced denominator divides the local mark equation on the finite chart.
Reading one scalar there and patching across the complement gives both residue identities. -/
theorem exists_actualProjectionPoleResidueRow
    (d x : ∀ b, Γ(X, O₅ f b)) (w u : Γ(X, O₅ f false ⊓ O₅ f true))
    (htrans : actualPoleRestrict inf_le_left (d false) =
      u * actualPoleRestrict inf_le_right (d true))
    (hx : actualPoleRestrict inf_le_left (d false) * w =
      actualPoleRestrict inf_le_left (x false) - u * actualPoleRestrict inf_le_right (x true))
    (hd : ∀ l, O₅ f l ⊓ B ≤ X.basicOpen (d l))
    (hc : O₅ f false ⊔ B = ⊤) (t : ∀ i, Γ(X, U i)) (ht : ∀ i, X.basicOpen (t i) = U i ⊓ B)
    (hAff : ∀ i, IsAffineOpen (U i ⊓ O₅ f false))
    (hr : ∀ i, (Ideal.span {actualPoleRestrict
      (show U i ⊓ O₅ f false ≤ O₅ f false from inf_le_right) (d false)}).IsRadical)
    (hk : ∀ i, ∀ y : Γ(X, U i ⊓ O₅ f false), ∃ c : K,
      actualPoleRestrict inf_le_left (t i) ∣ y - affineGroundConstants q (U i ⊓ O₅ f false) c)
    (z : (Fin m → K) → P₅ q U B)
    (hz : ∀ α i, actualPoleRestrict inf_le_left (t i) *
        (show Γ(X, U i ⊓ B) from z α i) =
      actualPoleRestrict inf_le_left (affineGroundConstants q (U i) (α i))) :
    ∃ α : Fin m → K, ActualProjectionPoleResiduesMatch q f U B d x (z α) := by
  choose α hα using fun i => exists_actualProjectionPole_first_residue q (t i)
    (d false) (x false) (ht i) (local_divisibility B (hAff i) (ht i) (hd false) (hr i)) (hk i)
  have he := actualProjectionPole_overlap_of_transition (O₅ f) d x w u htrans hx
  have hmatch (i : Fin m) (l : Bool) : ∃ a : Γ(X, U i ⊓ O₅ f l),
      actualPoleRestrict (show U i ⊓ O₅ f l ⊓ B ≤ U i ⊓ O₅ f l from inf_le_left)
          (actualPoleRestrict inf_le_right (x l)) =
        actualPoleRestrict inf_le_left (actualPoleRestrict inf_le_right (d l)) *
          (actualPoleRestrict (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
            (show Γ(X, U i ⊓ B) from z α i) + actualPoleRestrict inf_le_left a) := by
    simp only [actualPoleRestrict_comp]
    obtain ⟨a, ha⟩ := hα i (z α i) (hz α i)
    cases l
    · exact ⟨a, ha⟩
    · exact actualProjectionPole_transfer_residue hc (d false) (x false) (d true) (x true)
        w (z α i) (hd false) (hd true) he a ha
  exact ⟨α, fun j => hmatch (actualProjectionRepeatedVertex m j)
    (actualProjectionRepeatedLabel m j)⟩

end ProjectionPoleResidueRows

end WP.AlgebraicGeometry.MarkedCurves
