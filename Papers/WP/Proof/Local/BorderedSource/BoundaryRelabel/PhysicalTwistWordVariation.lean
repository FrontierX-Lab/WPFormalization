import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.SeparatingTwistTraceDerivative
import Papers.WP.Proof.Local.T0.PSLPositiveFrame
import Papers.WP.Proof.Geometry.HyperbolicNormalizer
import Papers.WP.Proof.Local.CoreMarking.Geometry

/-! Physical twist translations are independent of a normalizing frame's
origin, and preserve the literal cut-word formulas for one or two crossings. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped MatrixGroups UpperHalfPlane Pointwise

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CoreMarking
open WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicCollar (diagonal_val)
open WP.Geometry.HyperbolicThin (offDiagonal_zero_of_commute_diagonal commute_diagonal_matrices)
open WP.V5.RootedHolonomy.PositiveFrame (project commute_of_project_commute)

theorem actual_twist_translation_eq_of_normalizations
    (P Q : SL(2,ℝ)) (L : ℝ) (hL : 0 < L)
    (h : physicalAxisTranslation P L = physicalAxisTranslation Q L) (t : ℝ) :
    physicalAxisTranslation P t = physicalAxisTranslation Q t := by
  let C := Q⁻¹ * P
  have hC : Commute (project C) (project (diagonal L)) := by
    show project C * project (diagonal L) = project (diagonal L) * project C
    change project (P*diagonal L*P⁻¹) = project (Q*diagonal L*Q⁻¹) at h
    simp only [map_mul,map_inv] at h ⊢
    change (project Q)⁻¹ * project P * project (diagonal L) =
      project (diagonal L) * ((project Q)⁻¹ * project P)
    calc
      _ = (project Q)⁻¹ *
          (project P * project (diagonal L) * (project P)⁻¹) * project P := by group
      _ = _ := by rw [h]; group
  have hTrace : Matrix.trace (diagonal L).val ≠ 0 := by
    rw [trace_diagonal]
    exact ne_of_gt (mul_pos (by norm_num) (Real.cosh_pos _))
  have hSL : Commute (diagonal L) C := (commute_of_project_commute C _ hTrace hC).symm
  have hDiag (s : ℝ) : diagonal s 0 1 = 0 ∧ diagonal s 1 0 = 0 := by
    simp [diagonal_val]
  have hDistinct : diagonal L 0 0 ≠ diagonal L 1 1 := by
    intro he
    change (diagonal L).val 0 0 = (diagonal L).val 1 1 at he
    have he' : Real.exp (L/2) = Real.exp (-(L/2)) := by simpa [diagonal_val,Real.exp_neg] using he
    linarith only [Real.exp_injective he',hL]
  have hCD := offDiagonal_zero_of_commute_diagonal (diagonal L) C (hDiag L).1 (hDiag L).2 hDistinct hSL
  have ht := commute_diagonal_matrices C (diagonal t) hCD (hDiag t)
  change project (P*diagonal t*P⁻¹) = project (Q*diagonal t*Q⁻¹)
  apply congrArg project
  calc
    _ = Q * (C * diagonal t) * C⁻¹ * Q⁻¹ := by dsimp [C]; group
    _ = _ := by rw [ht.eq]; group

/-- The exact original mixed FN relation on an HNN single crossing gives
one axial insertion in the physical length, with the stable letter in its
original position and the actual vertex stabilizers unchanged. -/
theorem actual_nonseparatingTwist_single_crossing_length
    {R : CofiniteSurfaceGroup} {a : PSLAxis R.val} {D : CutSides a}
    (S : NonseparatingSides D) (rho tau : Representation R)
    (P : SL(2,ℝ)) (t : ℝ) (hTw : NonseparatingTwistRelation S rho tau P t)
    (u v : componentStabilizer a D.left) :
    physicalLength (tau.hom (u.val * S.stableLetter * v.val)) =
      physicalLength (physicalAxisTranslation P t * rho.hom (S.stableLetter * v.val * u.val)) := by
  rw [map_mul,map_mul,hTw.2.1 u,hTw.2.1 v,hTw.2.2,map_mul,map_mul]
  set U := rho.hom u.val
  set V := rho.hom v.val
  set S₀ := rho.hom S.stableLetter
  set T := physicalAxisTranslation P t
  have he : U * (T * S₀) * V = U * (T * (S₀ * V * U)) * U⁻¹ := by group
  rw [he,physicalLength_conjugate]

/-- An alternating word across an actual separating cuff gives the literal
two oppositely signed axial insertions. -/
theorem actual_separatingTwist_two_crossing_length
    {R : CofiniteSurfaceGroup} {a : PSLAxis R.val} (D : CutSides a)
    (rho tau : Representation R) (P : SL(2,ℝ)) (t : ℝ)
    (hTw : SeparatingTwistRelation D rho tau P t)
    (u : componentStabilizer a D.left) (v : componentStabilizer a D.right) :
    physicalLength (tau.hom (u.val * v.val)) =
      physicalLength (rho.hom u.val * physicalAxisTranslation P t *
        rho.hom v.val * (physicalAxisTranslation P t)⁻¹) := by
  rw [map_mul,hTw.2.1 u,hTw.2.2 v,mul_assoc (rho.hom u.val),mul_assoc (rho.hom u.val)]

/-- In the actual HNN mixed twist relation the chosen stable letter has
no effect on the resulting raw map, because two such letters differ by
a deck element in the original vertex stabilizer. -/
theorem nonseparatingTwistRelation_change_stableLetter
    {R : CofiniteSurfaceGroup} {a : PSLAxis R.val} {D : CutSides a}
    (S T : NonseparatingSides D) (rho tau : Representation R) (P : SL(2,ℝ)) (t : ℝ)
    (hTw : NonseparatingTwistRelation S rho tau P t) :
    NonseparatingTwistRelation T rho tau P t := by
  let c := S.stableLetter⁻¹ * T.stableLetter
  have hc : c ∈ componentStabilizer a D.left := by
    change c • componentRegion a D.left = componentRegion a D.left
    rw [show c = S.stableLetter⁻¹ * T.stableLetter from rfl,mul_smul]
    have hS : S.stableLetter • componentRegion a D.left = componentRegion a D.right := S.sideImage
    have hT : T.stableLetter • componentRegion a D.left = componentRegion a D.right := T.sideImage
    rw [hT,← hS,inv_smul_smul]
  have hEq : T.stableLetter = S.stableLetter * c := by dsimp [c]; group
  refine ⟨hTw.1,hTw.2.1,?_⟩
  have hcEq : tau.hom c = rho.hom c := hTw.2.1 ⟨c,hc⟩
  calc
    tau.hom T.stableLetter = tau.hom (S.stableLetter * c) := congrArg tau.hom hEq
    _ = physicalAxisTranslation P t * rho.hom (S.stableLetter * c) := by
      rw [map_mul tau.hom S.stableLetter c,map_mul rho.hom S.stableLetter c,
        hcEq,hTw.2.2,mul_assoc]
    _ = physicalAxisTranslation P t * rho.hom T.stableLetter := by rw [← hEq]

/-- The given nonseparating twist fixes the actual left chamber group
and acts by axial conjugation on the actual right chamber group. -/
theorem cut_side_readout_of_nonseparatingTwistRelation
    {R : CofiniteSurfaceGroup} {a : PSLAxis R.val} {D : CutSides a}
    (S : NonseparatingSides D) (rho tau : Representation R) (P : SL(2,ℝ)) (t : ℝ)
    (hTw : NonseparatingTwistRelation S rho tau P t) :
    SeparatingTwistRelation D rho tau P t := by
  refine ⟨hTw.1,hTw.2.1,fun v => ?_⟩
  let s := S.stableLetter
  let u := s⁻¹ * v.val * s
  have hu : u ∈ componentStabilizer a D.left := by
    change u • componentRegion a D.left = componentRegion a D.left
    have hS : s • componentRegion a D.left = componentRegion a D.right := S.sideImage
    have hv : v.val • componentRegion a D.right = componentRegion a D.right := v.property
    rw [show u = s⁻¹ * v.val * s from rfl,mul_smul,mul_smul,hS,hv,← hS,inv_smul_smul]
  have he : v.val = s * u * s⁻¹ := by dsimp only [u]; group
  have huEq : tau.hom u = rho.hom u := hTw.2.1 ⟨u,hu⟩
  have hsEq : tau.hom s = physicalAxisTranslation P t * rho.hom s := hTw.2.2
  calc
    tau.hom v.val = tau.hom (s * u * s⁻¹) := congrArg tau.hom he
    _ = physicalAxisTranslation P t * rho.hom (s * u * s⁻¹) *
        (physicalAxisTranslation P t)⁻¹ := by
      simp only [map_mul,map_inv,huEq,hsEq]
      group
    _ = _ := by rw [← he]

/-- Literal axial interpolation of a fixed HNN crossing word for every
parameter in the actual twist family. -/
theorem actual_nonseparatingTwist_crossing_differentiable
    {R : CofiniteSurfaceGroup} {a : PSLAxis R.val} {D : CutSides a}
    (S : NonseparatingSides D) (rho : Representation R) (tau : ℝ → Representation R)
    (T : SL(2,ℝ)) (hT : NormalizesImageAxis rho a.deck T)
    (hTw : ∀ t : ℝ, ∃ P : SL(2,ℝ), NonseparatingTwistRelation S rho (tau t) P t)
    (u v : componentStabilizer a D.left)
    (Q : SL(2,ℝ)) (M : ℝ) (hM : 0 < M)
    (hHol : rho.hom (S.stableLetter*v.val*u.val) = physicalAxisTranslation Q M) :
    ∃ k : ℝ, HasDerivAt (fun t : ℝ =>
      physicalLength ((tau t).hom (u.val*S.stableLetter*v.val))) k 0 := by
  obtain ⟨k,hk,_⟩ := actual_PSL_axial_insert_length_reciprocity T Q
    (physicalLength (rho.hom a.deck)) M hT.1 hM
  have he : (fun t : ℝ => physicalLength ((tau t).hom (u.val*S.stableLetter*v.val))) =
      (fun t : ℝ => physicalLength (physicalAxisTranslation T t * physicalAxisTranslation Q M)) := by
    funext t
    obtain ⟨P,hP⟩ := hTw t
    rw [actual_nonseparatingTwist_single_crossing_length S rho (tau t) P t hP u v,hHol]
    have hFrame := actual_twist_translation_eq_of_normalizations P T
      (physicalLength (rho.hom a.deck)) hT.1 (hP.1.2.symm.trans hT.2) t
    rw [hFrame]
  exact ⟨k,he ▸ hk⟩

#print axioms actual_twist_translation_eq_of_normalizations
#print axioms actual_nonseparatingTwist_single_crossing_length
#print axioms actual_separatingTwist_two_crossing_length
#print axioms nonseparatingTwistRelation_change_stableLetter
#print axioms cut_side_readout_of_nonseparatingTwistRelation
#print axioms actual_nonseparatingTwist_crossing_differentiable

end WP.V5.BoundaryRelabelProposal
