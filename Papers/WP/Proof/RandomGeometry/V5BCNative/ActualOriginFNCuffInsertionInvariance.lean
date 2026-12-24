import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNSignedLambdaVariation
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMarkedWallPermutation

/-! A true lifted cuff has one infinitesimal insertion independent of
the lift of its SL frame and its choice of the origin along the axis.
Reversing the crossing reverses the oriented motion and the row order
together, preserving the same physical derivative. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped MatrixGroups

namespace WP.V5.Brownian.BC

open WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicCollar (diagonal_add specialLinear_inv_neg)
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutTree
open WP.V5.RootedHolonomy.PositiveFrame (project)
open WP.V5.Local.BorderedWP.TraceCoordinates (sl_mk_eq_sign)

private theorem actual_origin_cuff_conjugator_derivative_congr
    (A B : SL(2, ℝ)) (s : ℝ)
    (h : ∀ t, A * diagonal (s * t) * A⁻¹ = B * diagonal (s * t) * B⁻¹) :
    A.val*Matrix.diagonal ![s/2,-s/2]*(A⁻¹).val =
      B.val*Matrix.diagonal ![s/2,-s/2]*(B⁻¹).val := by
  have hA := actual_origin_conjugated_cuff_insertion_variation A s
  have hB := actual_origin_conjugated_cuff_insertion_variation B s
  ext i j
  have he : (fun t => (A*diagonal (s*t)*A⁻¹) i j) =
      (fun t => (B*diagonal (s*t)*B⁻¹) i j) := funext fun t => congrArg (fun C => C i j) (h t)
  have hA' := hA i j
  rw [he] at hA'
  exact hA'.unique (hB i j)

/-- Changing the unsigned frame by a lift sign or an original axial
translation leaves exactly the same physical insertion coefficient. -/
theorem actual_origin_fn_cuff_insertion_axial_frame_invariant
    (M N Q : SL(2, ℝ)) (h s : ℝ) (k : ℤ) (A : SL(2, ℝ))
    (hA : A = Q * (diagonal h) ^ k ∨ A = -(Q * (diagonal h) ^ k)) :
    actualOriginCuffLambdaInsertion M N (A,s) = actualOriginCuffLambdaInsertion M N (Q,s) := by
  have he (t : ℝ) : A*diagonal (s*t)*A⁻¹ = Q*diagonal (s*t)*Q⁻¹ := by
    have hComm : Commute (diagonal h) (diagonal (s*t)) := by
      change diagonal h * diagonal (s*t) = diagonal (s*t) * diagonal h
      rw [←diagonal_add,←diagonal_add,add_comm]
    let P := (diagonal h)^k
    have hP : P * diagonal (s*t) = diagonal (s*t) * P := (hComm.zpow_left k).eq
    have hMove : (Q*P)*diagonal (s*t)*(Q*P)⁻¹ = Q*diagonal (s*t)*Q⁻¹ := by
      calc
        _ = Q*(P * diagonal (s*t))*P⁻¹*Q⁻¹ := by group
        _ = _ := by rw [hP]; group
    rcases hA with hA | hA
    · exact hA.symm ▸ hMove
    · rw [hA,neg_mul,specialLinear_inv_neg,neg_mul_neg]
      exact hMove
  have hJet := actual_origin_cuff_conjugator_derivative_congr A Q s he
  unfold actualOriginCuffLambdaInsertion
  congr 2
  change M.val * (A.val*Matrix.diagonal ![s/2,-s/2]*(A⁻¹).val) =
    M.val * (Q.val*Matrix.diagonal ![s/2,-s/2]*(Q⁻¹).val)
  rw [hJet]

/-- Two original deck words naming the same lifted cuff give the same
physical log-lambda insertion in the original marked representation. -/
theorem actual_origin_fn_cuff_insertion_independent_of_wall_representative
    {R : CofiniteSurfaceGroup} (a : PSLAxis R.val) (rho : Representation R)
    (Q : SL(2, ℝ)) (hQ : NormalizesImageAxis rho a.deck Q)
    (g d : Deck R.val) (G D : SL(2, ℝ)) (hG : project G = rho.hom g) (hD : project D = rho.hom d)
    (hWall : orderedLiftedWall R.val (fun _ : Fin 1 => a) 0 g =
      orderedLiftedWall R.val (fun _ : Fin 1 => a) 0 d)
    (M N : SL(2, ℝ)) (s : ℝ) :
    actualOriginCuffLambdaInsertion M N (G*Q,s) = actualOriginCuffLambdaInsertion M N (D*Q,s) := by
  obtain ⟨k,hk⟩ := (orderedLiftedWall_eq_same_label_iff R.val (fun _ : Fin 1 => a) 0 g d).mp hWall
  change a.deck^k = d⁻¹*g at hk
  have hWord : g = d*a.deck^k := by rw [hk]; group
  let L := physicalLength (rho.hom a.deck)
  have hAx : rho.hom a.deck = project (Q*diagonal L*Q⁻¹) := hQ.2
  have hPow : rho.hom a.deck ^ k = project (Q*(diagonal L)^k*Q⁻¹) := by
    rw [hAx,←project.map_zpow,conj_zpow]
  have hF : project (G*Q) = project ((D*Q)*(diagonal L)^k) := by
    calc
      _ = project D * project (Q*(diagonal L)^k*Q⁻¹) * project Q := by
        rw [project.map_mul,hG,hWord,map_mul,map_zpow,hPow,hD]
      _ = _ := by
        rw [←project.map_mul,←project.map_mul]
        apply congrArg project
        group
  exact actual_origin_fn_cuff_insertion_axial_frame_invariant M N (D*Q) L s k (G*Q)
    (sl_mk_eq_sign _ _ hF)

/-- The same crossed actual wall contributes the same variation if the
original path is traversed from its opposite ideal endpoint. -/
theorem actual_origin_fn_cuff_insertion_edge_reversal
    (M N Q : SL(2, ℝ)) (s x y : ℝ) (hxy : x ≠ y)
    (hM : (M * Q) 1 0 ≠ 0) (hN : (N * Q) 1 0 ≠ 0)
    (hX : (M * Q) 1 1 = -x * (M * Q) 1 0) (hY : (N * Q) 1 1 = -y * (N * Q) 1 0) :
    actualOriginCuffLambdaInsertion M N (Q,s) =
      actualOriginCuffLambdaInsertion N M (Q,-s) := by
  rw [actual_origin_fn_cuff_lambda_insertion_axis_readout M N Q s x y hxy hM hN hX hY,
    actual_origin_fn_cuff_lambda_insertion_axis_readout N M Q (-s) y x
      (Ne.symm hxy) hN hM hY hX]
  unfold actualOriginCrossingTwistRate
  rw [add_comm y x,show 2 * (y-x) = -(2 * (x-y)) by ring,div_neg]
  ring

end WP.V5.Brownian.BC
