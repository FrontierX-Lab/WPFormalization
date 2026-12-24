import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginLogLambdaBlocks
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginOrientedSideInvolution

/-! Changing the normalized decoration at each actual cusp contributes a
cyclic sum on the physical directed sides. The genuine gluing involution
cancels it on the finite quotient, including the retained cusp folds. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Brownian.BC

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel

/-- The change of the cyclic triangle expression is a literal sum of
signed endpoint decoration terms over its three directed sides. -/
def actualOriginFNDecorationBoundary (u v U V : Fin 3 → ℝ) (k : Fin 3) : ℝ :=
  -2 * ((U k-U (k+1))*v k - (V k-V (k+1))*u k +
    U k*V (k+1) - U (k+1)*V k)

theorem actual_origin_fn_decoration_change_is_boundary (u v U V : Fin 3 → ℝ) :
    actualOriginCyclicLogLambdaPair (fun k => u k + U k + U (k+1))
        (fun k => v k + V k + V (k+1)) - actualOriginCyclicLogLambdaPair u v =
      ∑ k, actualOriginFNDecorationBoundary u v U V k := by
  rw [Fin.sum_univ_three]
  unfold actualOriginCyclicLogLambdaPair actualOriginFNDecorationBoundary
  simp only [show (0 : Fin 3) + 1 = 1 by decide,
    show (1 : Fin 3) + 1 = 2 by decide,show (2 : Fin 3) + 1 = 0 by decide]
  ring

variable {Δ : SurfaceGroup} {n : ℕ} (S : LabelledCuspGeometry Δ n) (i : Fin n)
  [Fintype (ActualOriginQuotientFanCell S i)]

local notation "Cell" => ActualOriginQuotientFanCell S i
local notation "Side" => ActualOriginQuotientDirectedSide S i

/-- The actual finite quotient cyclic log-lambda sum is independent of
the endpoint rescaling. Its two arguments may vary the cusp scales
independently, and reversal uses the original physical side involution. -/
theorem actual_origin_fn_cyclic_sum_independent_of_cusp_decoration
    (hf : let _ := S.discrete
          let _ := S.free
          OrbitSurface.area S.lift.group univ ≠ ⊤)
    (u v U V : Cell → Fin 3 → ℝ)
    (hEdge : ∀ s : Side,
      let t := actualOriginQuotientSideMate S i hf s
      u t.1 t.2 = u s.1 s.2 ∧ v t.1 t.2 = v s.1 s.2)
    (hEnd : ∀ s : Side,
      let t := actualOriginQuotientSideMate S i hf s
      U t.1 t.2 = U s.1 (s.2+1) ∧ U t.1 (t.2+1) = U s.1 s.2 ∧
        V t.1 t.2 = V s.1 (s.2+1) ∧ V t.1 (t.2+1) = V s.1 s.2) :
    (∑ t : Cell, actualOriginCyclicLogLambdaPair
      (fun k => u t k + U t k + U t (k+1)) (fun k => v t k + V t k + V t (k+1))) =
      ∑ t : Cell, actualOriginCyclicLogLambdaPair (u t) (v t) := by
  classical
  let e := (actual_origin_quotient_side_mate_involutive S i hf).toPerm
  let L (s : Side) := actualOriginFNDecorationBoundary (u s.1) (v s.1) (U s.1) (V s.1) s.2
  have hr (s : Side) : L (e s) = -L s := by
    rcases hEdge s with ⟨hu,hv⟩
    rcases hEnd s with ⟨hU,hU',hV,hV'⟩
    change L (actualOriginQuotientSideMate S i hf s) = -L s
    dsimp only [L,actualOriginFNDecorationBoundary]
    rw [hu,hv,hU,hU',hV,hV']
    ring
  have hZero : (∑ s : Side, L s) = 0 := by
    have h : (∑ s : Side, L (e s)) = ∑ s : Side, L s :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    simp_rw [hr,Finset.sum_neg_distrib] at h
    linarith
  apply sub_eq_zero.mp
  rw [←Finset.sum_sub_distrib]
  simp_rw [actual_origin_fn_decoration_change_is_boundary]
  exact (Fintype.sum_prod_type L) ▸ hZero

end WP.V5.Brownian.BC
