import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualBCTwoLeafPhysicalLength
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualBCTwoLeafTwistTrace
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualBCFrameTwistDerivative
import Papers.WP.Proof.Local.T0.PSLPositiveFrame

/-! The cubic-frame axial deformation uses the positive representative
of the product of the two original child folds. Its signed trace slope
has the original physical-length normalization. -/

noncomputable section
set_option autoImplicit false
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open WP.V5.Brownian.BC.Geometry WP.V5.Local WP.V5.Local.FN WP.V5.Local.CoreMarking
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification

local notation "q" => (QuotientGroup.mk' (Subgroup.center SL(2, ℝ)) : SL(2, ℝ) →* PSL2)

/-- The signed trace of the root fold and the axially deformed right fold
is read in the original cubic frame. -/
def bcAxialCrossingTrace (C B P : SL(2, ℝ)) (t : ℝ) : ℝ :=
  let T := P * diagonal t * P⁻¹
  2 - Matrix.trace (C * T * B * T⁻¹).val

private theorem bcChildFoldProduct_trace_negative (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    Matrix.trace (bcChildFoldSL 1 (Real.log y) * bcChildFoldSL 2 (-Real.log x)).val < -2 := by
  rw [bc_cubic_child_pair_trace x y hx hy]
  have h4 : 4 < (x+y+1)^2 / (x*y) := by
    apply (lt_div_iff₀ (mul_pos hx hy)).mpr
    nlinarith only [sq_nonneg (x-y),hx,hy]
  linarith

/-- The positive representative of the two actual child folds normalizes
the true diagonal axial motion, giving the signed second trace slope. -/
theorem bc_two_leaf_fold_axial_trace_derivative (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    let A := bcChildFoldSL 1 (Real.log y)
    let B := bcChildFoldSL 2 (-Real.log x)
    let C := bcChildFoldSL 0 (Real.log (x/y))
    let l := translationLength (A * B)
    let s := x+y+1
    ∃ P : SL(2, ℝ), physicalAxisTranslation P l = q (A * B) ∧
      HasDerivAt (bcAxialCrossingTrace C B P)
        (-((s^2/(x*y)) * (s^2/y) * (1+x-y)/s) / (2 * Real.sinh (l/2))) 0 := by
  intro A B C l s
  let K := -(A * B)
  have hTr := bcChildFoldProduct_trace_negative x y hx hy
  change Matrix.trace (A * B).val < -2 at hTr
  have hK : 2 < Matrix.trace K.val := by
    change 2 < Matrix.trace (-((A * B).val))
    rw [Matrix.trace_neg]
    linarith
  have hAbs : 2 < |Matrix.trace K.val| := by rwa [abs_of_pos (by linarith)]
  have hl : 0 < l := by
    change 0 < translationLength (A * B)
    rw [← translationLength_neg]
    exact translationLength_pos K hAbs
  have hLen : traceLength K = l :=
    (translationLength_eq_traceLength K hAbs).symm.trans (translationLength_neg (A * B))
  obtain ⟨P, hP⟩ := normal_form_of_trace_pos K hK
  rw [hLen] at hP
  refine ⟨P, ?_, ?_⟩
  · exact (congrArg q hP).symm.trans (WP.V5.RootedHolonomy.PositiveFrame.project_neg (A * B))
  · obtain hDeriv := actual_bc_axial_twist_trace_derivative C K B P l hl hP
    have hComm := bc_two_leaf_fold_commutator_trace x y hx hy
    change Matrix.trace (C.val * ((A.val * B.val) * B.val - B.val * (A.val * B.val))) = _ at hComm
    have hNeg : Matrix.trace (C.val * (K.val * B.val - B.val * K.val)) =
        -Matrix.trace (C.val * ((A.val * B.val) * B.val - B.val * (A.val * B.val))) := by
      simp only [K, Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_mul,
        Matrix.neg_mul, Matrix.mul_neg]
      rw [show -(A.val * B.val * B.val) - -(B.val * (A.val * B.val)) =
        -(A.val * B.val * B.val - B.val * (A.val * B.val)) by abel,
        Matrix.mul_neg, Matrix.trace_neg]
    rw [hNeg,hComm,neg_neg] at hDeriv
    have hT := (hasDerivAt_const (0 : ℝ) (2 : ℝ)).sub hDeriv
    change HasDerivAt
      ((fun _ : ℝ => (2 : ℝ)) - fun t => Matrix.trace
        (C * (P * diagonal t * P⁻¹) * B * (P * diagonal t * P⁻¹)⁻¹).val)
      _ 0
    simpa only [zero_sub, neg_div, s] using hT

/-- The exact axial deformation of the original two-leaf folds has the
claimed slope in the original cubic frame. Its axial length is the
Poincaré translation length of the two original child deck elements. -/
theorem actual_bc_two_leaf_axial_trace_derivative (p : ℝ × ℝ)
    (hp : p ∈ actualBCTwoLeafOpenCell) (D : DevelopingAtlas (.inl (actualBCTwoLeafTree p))) :
    let t := actualBCTwoLeafTree p
    let v := addressVertex (.inl t) [] (by rfl)
    let vL := addressVertex (.inl t) [false] (by rfl)
    let vR := addressVertex (.inl t) [true] (by rfl)
    let x := vertexLambdas (.inl t) v 1
    let y := vertexLambdas (.inl t) v 2
    let _A := bcChildFoldSL 1 (Real.log y)
    let B := bcChildFoldSL 2 (-Real.log x)
    let C := bcChildFoldSL 0 (Real.log (x/y))
    let g := foldGenerator D vL * foldGenerator D vR
    let l := physicalLength g
    let s := x+y+1
    ∃ P : SL(2, ℝ),
      physicalAxisTranslation P l = (D.chart v)⁻¹ * g * D.chart v ∧
      (∀ t : ℝ,
        let T := P * diagonal t * P⁻¹
        q (C * T * B * T⁻¹) =
          (D.chart v)⁻¹ * foldGenerator D (rootVertex (.inl (actualBCTwoLeafTree p))) * D.chart v *
            physicalAxisTranslation P t * ((D.chart v)⁻¹ * foldGenerator D vR * D.chart v) *
            (physicalAxisTranslation P t)⁻¹) ∧
      HasDerivAt (bcAxialCrossingTrace C B P)
        (-((s^2/(x*y)) * (s^2/y) * (1+x-y)/s) / (2 * Real.sinh (l/2))) 0 := by
  intro t v vL vR x y A B C g l s
  obtain ⟨_, hxval, hyval⟩ := actual_bc_two_leaf_root_lambda p
  have hSin := Real.sin_pos_of_pos_of_lt_pi (add_pos hp.1 hp.2.1) hp.2.2
  have hx : 0 < x := by
    change 0 < vertexLambdas (.inl t) v 1
    rw [hxval]
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi hp.1 (by linarith [hp.2.1,hp.2.2])) hSin
  have hy : 0 < y := by
    change 0 < vertexLambdas (.inl t) v 2
    rw [hyval]
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi hp.2.1 (by linarith [hp.1,hp.2.2])) hSin
  obtain ⟨hC, hA, hB⟩ := actual_bc_two_leaf_fold_matrices p hp D
  change q A = (D.chart v)⁻¹ * foldGenerator D vL * D.chart v at hA
  change q B = (D.chart v)⁻¹ * foldGenerator D vR * D.chart v at hB
  change q C = (D.chart v)⁻¹ * foldGenerator D (rootVertex (.inl t)) * D.chart v at hC
  have hAB : q (A * B) = (D.chart v)⁻¹ * g * D.chart v := by
    rw [map_mul,hA,hB]
    dsimp only [g]
    group
  have hLen : translationLength (A * B) = l := by
    change physicalLength (q (A * B)) = physicalLength g
    rw [hAB]
    simpa only [inv_inv] using physicalLength_conjugate g (D.chart v)⁻¹
  obtain ⟨P, hP, hDeriv⟩ := bc_two_leaf_fold_axial_trace_derivative x y hx hy
  change physicalAxisTranslation P (translationLength (A * B)) = q (A * B) at hP
  change HasDerivAt (bcAxialCrossingTrace C B P)
    (_ / (2 * Real.sinh (translationLength (A * B) / 2))) 0 at hDeriv
  rw [hLen,hAB] at hP
  rw [hLen] at hDeriv
  refine ⟨P,hP,?_,hDeriv⟩
  intro u
  let T := P * diagonal u * P⁻¹
  change q (C * T * B * T⁻¹) = _
  rw [map_mul,map_mul,map_mul,map_inv,hC,hB]
  rfl

end WP.V5.Brownian.BC.FiniteForestGeometry
