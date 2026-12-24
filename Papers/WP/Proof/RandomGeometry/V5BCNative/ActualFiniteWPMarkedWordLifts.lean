import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPShapeRawTerminalCoordinates
import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.LocalParabolicSLFrame

/-! Continuous nearby marked representations lift on the original free
terminal alphabet with the literal positive parabolic signs. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped MatrixGroups Topology
open Filter
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Local.BorderedWP.TraceCoordinates
open WP.V5.Local.BorderedSource
open WP.V5.RootedHolonomy.PositiveFrame (project)
open WP.V5.Brownian.BC.Geometry

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common VertexRoot FiniteForestCoding

private theorem positive_sl_lifts_eq (A B : SL(2, ℝ)) (hA : 0 < Matrix.trace A.val)
    (hB : 0 < Matrix.trace B.val) (hP : project A = project B) : A = B := by
  rcases sl_mk_eq_sign A B hP with he | he
  · exact he
  · have h := congrArg (fun M : SL(2, ℝ) => Matrix.trace M.val) he
    rw [Matrix.SpecialLinearGroup.coe_neg,Matrix.trace_neg] at h
    linarith only [h,hA,hB]

private theorem trace_two_of_project_parabolic (A : SL(2, ℝ))
    (hP : IsParabolicPSL (project A)) (hPos : 0 < Matrix.trace A.val) :
    Matrix.trace A.val = 2 := by
  have h := (isParabolicPSL_iff_originalAbsoluteTrace (project A)).mp hP |>.2
  change originalAbsoluteTrace (QuotientGroup.mk (A : SL(2, ℝ))) = 2 at h
  rwa [originalAbsoluteTrace_project,abs_of_pos hPos] at h

/-- For a continuous family on the original free marked generators, nearby
positive lifts agree on every original word and retain the actual base lifts. -/
theorem exists_actual_finite_wp_continuous_word_lifts {X : Type*} [TopologicalSpace X]
    (s : Shape) (z : Coordinates s) (x : X)
    (rho : X → FreeGroup (LeafIndex s) →* PSL2)
    (hContinuous : ∀ j : LeafIndex s, ContinuousAt (fun t => rho t (FreeGroup.of j)) x)
    (hPar : ∀ᶠ t in 𝓝 x, ∀ j : LeafIndex s, IsParabolicPSL (rho t (FreeGroup.of j)))
    (hBase : ∀ j : LeafIndex s, rho x (FreeGroup.of j) =
      project (actualFiniteShapeRelativeWordSL s z (FreeGroup.of j))) :
    ∃ B : X → FreeGroup (LeafIndex s) →* SL(2, ℝ),
      (∀ w, ContinuousAt (fun t => B t w) x) ∧
      (∀ w, B x w = actualFiniteShapeRelativeWordSL s z w) ∧
      ∀ᶠ t in 𝓝 x, (∀ w, project (B t w) = rho t w) ∧
        ∀ j : LeafIndex s, Matrix.trace (B t (FreeGroup.of j)).val = 2 := by
  have hLocal (j : LeafIndex s) := exists_continuousAt_parabolic_SL_lift
    (rho x (FreeGroup.of j)) (hPar.self_of_nhds j)
  choose F hF hLift using hLocal
  let M (t : X) (j : LeafIndex s) := F j (rho t (FreeGroup.of j))
  let B (t : X) := FreeGroup.lift (M t)
  have hC (j : LeafIndex s) : ContinuousAt (fun t => M t j) x :=
    (hF j).comp' (f := fun t => rho t (FreeGroup.of j)) (hContinuous j)
  have hNear : ∀ᶠ t in 𝓝 x, ∀ j : LeafIndex s,
      project (M t j) = rho t (FreeGroup.of j) ∧ 0 < Matrix.trace (M t j).val := by
    apply Filter.eventually_all.mpr
    intro j
    exact (hContinuous j).tendsto.eventually (hLift j)
  refine ⟨B,?_,?_,?_⟩
  · intro w
    induction w using FreeGroup.induction_on with
    | one => simp only [map_one]; exact continuousAt_const
    | of j => simpa only [B,FreeGroup.lift_apply_of] using hC j
    | inv_of j h => simp only [map_inv]; exact h.inv
    | mul a b ha hb => simp only [map_mul]; exact ha.mul hb
  · have hEq (j : LeafIndex s) : B x (FreeGroup.of j) =
        actualFiniteShapeRelativeWordSL s z (FreeGroup.of j) := by
      simp only [B,FreeGroup.lift_apply_of]
      have hTr := actual_finite_shape_positive_terminal_trace s z j
      apply positive_sl_lifts_eq _ _ (hNear.self_of_nhds j).2 (by rw [hTr]; norm_num)
      exact ((hNear.self_of_nhds j).1).trans (hBase j)
    exact fun w => DFunLike.congr_fun (FreeGroup.ext_hom _ _ hEq) w
  · filter_upwards [hNear,hPar] with t ht hp
    have hProj : project.comp (B t) = rho t := by
      apply FreeGroup.ext_hom
      intro j
      simpa only [MonoidHom.comp_apply,B,FreeGroup.lift_apply_of] using (ht j).1
    refine ⟨DFunLike.congr_fun hProj,fun j => ?_⟩
    simp only [B,FreeGroup.lift_apply_of]
    exact trace_two_of_project_parabolic _ ((ht j).1.symm ▸ hp j) (ht j).2

end WP.V5.Brownian.BC.FiniteForestGeometry
