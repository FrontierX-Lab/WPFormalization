import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNCutChamberTransport
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNSignedCutInsertions
import Papers.WP.Proof.Local.BorderedWP.TraceCoordinates.PeripheralLengths

/-! For an actual marked ideal arc, two genuine peripheral normalizations
can differ only by the projective sign of their decorated bottom row.
The physical lambda length therefore reads the transport of its actual
end chambers in the original cuff's cut tree. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Brownian.BC

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutTree WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open WP.V5.RootedHolonomy.PositiveFrame (project)
open WP.V5.Local.BorderedWP.TraceCoordinates (sl_mk_eq_sign)
open WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.AxisClassification (unipotent)

/-- Two genuine cusp rows of the same fixed peripheral normalization
have equal decorated lower rows up to sign. -/
theorem actual_origin_normalized_peripheral_row_unique (M N : SL(2, ℝ)) (d : PSL2)
    (q : ℝ) (hq : q ≠ 0)
    (hM : project M * d * (project M)⁻¹ = project (unipotent q))
    (hN : project N * d * (project N)⁻¹ = project (unipotent q)) :
    ∃ e ∈ ({1,-1} : Set ℝ), ∀ j : Fin 2, N 1 j = e * M 1 j := by
  let A := N * M⁻¹
  let U := unipotent q
  have hp : project (A*U) = project (U*A) := by
    have hA : project A = project N * (project M)⁻¹ := by
      simp only [A,project.map_mul,project.map_inv]
    simp only [project.map_mul,project.map_inv,A,U]
    change project N * (project M)⁻¹ * project (unipotent q) =
      project (unipotent q) * (project N * (project M)⁻¹)
    calc
      _ = project N * (project M)⁻¹ * (project M * d * (project M)⁻¹) := by rw [hM]
      _ = (project N * d * (project N)⁻¹) * (project N * (project M)⁻¹) := by group
      _ = _ := by rw [hN]
  have hS : A*U = U*A ∨ A*U = -(U*A) := sl_mk_eq_sign _ _ hp
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 :=
    (Matrix.det_fin_two A.val).symm.trans A.det_coe
  have hr : A 1 0 = 0 ∧ (A 1 1 = 1 ∨ A 1 1 = -1) := by
    rcases hS with h | h
    · have h₁ := congrArg (fun B : SL(2, ℝ) => B 1 1) h
      have h₂ := congrArg (fun B : SL(2, ℝ) => B 0 1) h
      norm_num [U,unipotent,Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two]
        at h₁ h₂
      have hL : A 1 0 = 0 := h₁.resolve_right hq
      have hD : A 0 0 = A 1 1 := by
        have hm : (A 0 0 - A 1 1)*q = 0 := by linarith only [h₂]
        exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right hq)
      refine ⟨hL,sq_eq_one_iff.mp ?_⟩
      simpa only [hD,hL,mul_zero,sub_zero,pow_two] using hdet
    · have h₁ := congrArg (fun B : SL(2, ℝ) => B 1 0) h
      have h₂ := congrArg (fun B : SL(2, ℝ) => B 1 1) h
      norm_num [U,unipotent,Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_neg,
        Matrix.neg_apply,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two] at h₁ h₂
      have hL : A 1 0 = 0 := by linarith only [h₁]
      have hD : A 1 1 = 0 := by rw [hL,zero_mul,zero_add] at h₂; linarith only [h₂]
      rw [hL,hD,mul_zero,mul_zero,sub_zero] at hdet
      exact (zero_ne_one hdet).elim
  refine ⟨A 1 1,hr.2,fun j => ?_⟩
  have he : N = A*M := by dsimp only [A]; group
  nth_rw 1 [he]
  simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two,
    hr.1,zero_mul,zero_add]

/-- The physical lambda is independent of the choice of normalized
representatives of the two original oriented peripherals. -/
theorem actual_origin_lambda_equal_of_normalized_peripheral_rows
    (M N M' N' : SL(2, ℝ)) (d e : PSL2) (q r : ℝ) (hq : q ≠ 0) (hr : r ≠ 0)
    (hM : project M * d * (project M)⁻¹ = project (unipotent q))
    (hM' : project M' * d * (project M')⁻¹ = project (unipotent q))
    (hN : project N * e * (project N)⁻¹ = project (unipotent r))
    (hN' : project N' * e * (project N')⁻¹ = project (unipotent r)) :
    actualOriginPhysicalLambda M N = actualOriginPhysicalLambda M' N' := by
  obtain ⟨c,hc,hRow⟩ := actual_origin_normalized_peripheral_row_unique M M' d q hq hM hM'
  obtain ⟨b,hb,hRow'⟩ := actual_origin_normalized_peripheral_row_unique N N' e r hr hN hN'
  unfold actualOriginPhysicalLambda
  rw [hRow 0,hRow 1,hRow' 0,hRow' 1]
  rw [show (c * M 1 0) * (b * N 1 1) - (c * M 1 1) * (b * N 1 0) =
    c*b*(M 1 0*N 1 1-M 1 1*N 1 0) by ring,abs_mul,abs_mul]
  have hc' : |c| = 1 := by rcases hc with rfl | rfl <;> norm_num
  have hb' : |b| = 1 := by rcases hb with rfl | rfl <;> norm_num
  rw [hc',hb',one_mul,one_mul]

variable {R : CofiniteSurfaceGroup} (a : PSLAxis R.val) (D : CutSides a)

local notation "A" => (fun _ : Fin 1 => a)
local notation "T" => dualGraph R.val A

/-- The actual physical lambda between the two marked endpoints is the
literal original lambda with the whole signed chamber path applied to
one row. This holds throughout the same physical FN twist family. -/
theorem actual_origin_twist_lambda_from_signed_chamber_walk
    (hSimple : InjOn (projection R.val ∘ a.axis) (Ico 0 a.period))
    (rho : Representation R) (sigma : ℝ → Representation R) (Q : SL(2, ℝ))
    (hSep : SeparatingPresentation.{0} D)
    (hTw : ∀ t, SeparatingTwistRelation D rho (sigma t) Q t)
    {x y : Vertex R.val A} (p : (T).Walk x y)
    (d e : Deck R.val) (hd : d • x = x) (he : e • y = y)
    (M N : SL(2, ℝ)) (M' N' : ℝ → SL(2, ℝ)) (q r : ℝ) (hq : q ≠ 0) (hr : r ≠ 0)
    (hM : project M * rho.hom d * (project M)⁻¹ = project (unipotent q))
    (hN : project N * rho.hom e * (project N)⁻¹ = project (unipotent r))
    (hM' : ∀ t, project (M' t) * (sigma t).hom d * (project (M' t))⁻¹ = project (unipotent q))
    (hN' : ∀ t, project (N' t) * (sigma t).hom e * (project (N' t))⁻¹ = project (unipotent r)) :
    ∃ L : List (SL(2, ℝ) × ℝ), L.length = p.length ∧
      List.Forall₂ (ActualOriginFNCutDartMatches a D rho Q) p.darts L ∧
      (∀ e ∈ L, e.2 = 1 ∨ e.2 = -1) ∧
      ∀ t, actualOriginPhysicalLambda (M' t) (N' t) =
        actualOriginPhysicalLambda
          (M * (L.map fun (s : SL(2, ℝ) × ℝ) => s.1*diagonal (s.2*t)*s.1⁻¹).prod) N := by
  obtain ⟨L,hLen,hDarts,hPath,hSigns,_⟩ :=
    actual_origin_singleton_walk_signed_variation a D hSimple rho Q (hTw 0).1 p
  refine ⟨L,hLen,hDarts,hSigns,fun t => ?_⟩
  obtain ⟨hT,hWalk,hDeck⟩ :=
    actual_origin_singleton_twist_chamber_transport a D hSimple rho (sigma t) Q t hSep (hTw t)
  let Z := treePathProduct hT (original_singleton_physical_weight a D rho Q t)
    (actualSingleCutComponentEquiv R.val a D.left)
  obtain ⟨X,hX⟩ := QuotientGroup.mk_surjective (Z x)
  change project X = Z x at hX
  let W := (L.map fun (s : SL(2, ℝ) × ℝ) => s.1*diagonal (s.2*t)*s.1⁻¹).prod
  have hY : project (X*W) = Z y := by
    have h := hWalk x y p
    change Z y = Z x * treeWalkProduct (original_singleton_physical_weight a D rho Q t) p at h
    rw [project.map_mul,hX,h,hPath t]
  have hD := hDeck d x
  have hE := hDeck e y
  change (sigma t).hom d * Z x = Z (d • x) * rho.hom d at hD
  change (sigma t).hom e * Z y = Z (e • y) * rho.hom e at hE
  rw [hd,←hX] at hD
  rw [he,←hY] at hE
  have hM₁ := actual_origin_singleton_twist_preserves_peripheral_normalization rho (sigma t)
    d X M (project (unipotent q)) hM hD
  have hN₁ := actual_origin_singleton_twist_preserves_peripheral_normalization rho (sigma t)
    e (X*W) N (project (unipotent r)) hN hE
  rw [actual_origin_lambda_equal_of_normalized_peripheral_rows (M' t) (N' t)
    (M*X⁻¹) (N*(X*W)⁻¹) ((sigma t).hom d) ((sigma t).hom e) q r hq hr (hM' t) hM₁ (hN' t) hN₁]
  change actualOriginPhysicalLambda (M*X⁻¹) (N*(X*W)⁻¹) = actualOriginPhysicalLambda (M*W) N
  rw [actual_origin_physical_lambda_chamber_path,
    ←actual_origin_physical_lambda_right_frame (M*W) N W⁻¹,mul_assoc, mul_inv_cancel,mul_one]

end WP.V5.Brownian.BC
