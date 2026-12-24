import Papers.WP.Proof.Geometry.ActualCallerTrialDescent.ActualCallerCyclicDescent
import Papers.WP.Proof.Geometry.ActualDomainInjectiveCell.ActualCallerCellInjectivity

/-! Whole physical-band fibres in the SAME child quotient are controlled by
normalizing the real angular coordinate with the original signed deck powers.
The period-cell injectivity theorem is applied only after this real reduction. -/

noncomputable section

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut

variable (Gamma : Subgroup SL(2, ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))
    (z : ℍ) (hz : z ∈ cutOpen Gamma F)
    (c : Classes.Primitive Gamma) (hc : c ∈ F) (delta : Gamma)
    (hfrontier : axisLift Gamma c delta ⊆ frontier (pieceDomain Gamma F z))

include hs hd hz hc hfrontier

theorem actual_caller_projection_normalize_angle (p : Plane) :
    OrbitSurface.projection (pieceGroup Gamma F z)
      ((actualCutLiftFermiChart Gamma c delta).symm (p.1, Int.fract p.2)) =
    OrbitSurface.projection (pieceGroup Gamma F z)
      ((actualCutLiftFermiChart Gamma c delta).symm p) := by
  let K := pieceGroup Gamma F z
  let e := actualCutLiftFermiChart Gamma c delta
  let eta : K := ⟨cutLiftGenerator Gamma c delta,
    cutLiftGenerator_mem_pieceGroup Gamma F hs hd z hz c hc delta hfrontier⟩
  have he : (eta ^ Int.floor p.2) • e.symm (p.1, Int.fract p.2) = e.symm p := by
    apply e.injective
    change e ((cutLiftGenerator Gamma c delta : SL(2, ℝ)) ^ Int.floor p.2 •
      e.symm (p.1, Int.fract p.2)) = e (e.symm p)
    rw [actualCutLiftFermiChart_zpow, e.apply_symm_apply, e.apply_symm_apply]
    exact Prod.ext rfl (Int.fract_add_floor p.2)
  exact (OrbitSurface.projection_smul K (eta ^ Int.floor p.2)
    (e.symm (p.1, Int.fract p.2))).symm.trans (congrArg (OrbitSurface.projection K) he)

theorem actual_caller_periodic_values_on_band_fibre (lo hi : ℝ)
    (hwidth : ∀ r ∈ Icc lo hi, |r| <
      Real.arsinh (1 / Real.sinh (Classes.length Gamma c / 2)))
    (w : Plane → ℂ) (hw : cylinderPeriodic w) (p q : Plane)
    (hp : p.1 ∈ Icc lo hi) (hq : q.1 ∈ Icc lo hi)
    (he : OrbitSurface.projection (pieceGroup Gamma F z)
      ((actualCutLiftFermiChart Gamma c delta).symm p) =
        OrbitSurface.projection (pieceGroup Gamma F z)
          ((actualCutLiftFermiChart Gamma c delta).symm q)) : w p = w q := by
  let e := actualCutLiftFermiChart Gamma c delta
  have hpn := actual_caller_projection_normalize_angle Gamma F hs hd z hz c hc delta hfrontier p
  have hqn := actual_caller_projection_normalize_angle Gamma F hs hd z hz c hc delta hfrontier q
  have hnorm := (actual_child_lift_closed_cell_projection_inj Gamma F z c delta
    (hs c hc) lo hi hwidth)
    ⟨(p.1, Int.fract p.2), ⟨hp, Int.fract_nonneg _, Int.fract_lt_one _⟩, rfl⟩
    ⟨(q.1, Int.fract q.2), ⟨hq, Int.fract_nonneg _, Int.fract_lt_one _⟩, rfl⟩
    (hpn.trans (he.trans hqn.symm))
  have hcoords : (p.1, Int.fract p.2) = (q.1, Int.fract q.2) := by
    simpa only [e, Homeomorph.apply_symm_apply] using congrArg e hnorm
  have hval (x : Plane) : w (x.1, Int.fract x.2) = w x := by
    have ht : Function.Periodic (fun theta => w (x.1, theta)) 1 := hw x.1
    have hh := ht.int_mul (Int.floor x.2) (Int.fract x.2)
    simpa only [mul_one, Int.fract_add_floor] using hh.symm
  exact (hval p).symm.trans ((congrArg w hcoords).trans (hval q))

end WP.V5.Stage1.FermiCollar
