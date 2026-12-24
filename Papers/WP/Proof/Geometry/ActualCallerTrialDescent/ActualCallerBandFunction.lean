import Papers.WP.Proof.Geometry.ActualCallerTrialDescent.ActualCallerBandFibres
import Papers.WP.Proof.Geometry.ActualDomainInjectiveCell.ActualDomainInjectiveCell

/-! A periodic trial is genuinely realized on the SAME actual child-domain
quotient. Its entire physical band, with unrestricted real angular coordinate,
agrees pointwise with the original trial; no desired descent field is assumed. -/

noncomputable section

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain

theorem actual_child_band_function (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))
    (z : ℍ) (hz : z ∈ cutOpen Gamma F) (c : Classes.Primitive Gamma) (hc : c ∈ F)
    (delta : Gamma) (hfrontier : axisLift Gamma c delta ⊆ frontier (pieceDomain Gamma F z))
    (C : Set ℍ) (base : C) (lo hi : ℝ)
    (hwidth : ∀ r ∈ Icc lo hi, |r| <
      Real.arsinh (1 / Real.sinh (Classes.length Gamma c / 2)))
    (hsub : (actualCutLiftFermiChart Gamma c delta).symm ''
      (Icc lo hi ×ˢ (univ : Set ℝ)) ⊆ C)
    (w : Plane → ℂ) (hp : cylinderPeriodic w) :
    ∃ U : Space (pieceGroup Gamma F z) C → ℂ,
      ∀ p : Plane, p.1 ∈ Icc lo hi →
        U (projection (pieceGroup Gamma F z) C base
          ((actualCutLiftFermiChart Gamma c delta).symm p)) = w p := by
  classical
  let K := pieceGroup Gamma F z
  let e := actualCutLiftFermiChart Gamma c delta
  let has (q : Space K C) : Prop := ∃ p : Plane,
    p.1 ∈ Icc lo hi ∧ projection K C base (e.symm p) = q
  let U (q : Space K C) : ℂ := if h : has q then w (Classical.choose h) else 0
  refine ⟨U, ?_⟩
  intro p hpr
  have hex : has (projection K C base (e.symm p)) := ⟨p, hpr, rfl⟩
  change (if h : has (projection K C base (e.symm p)) then w (Classical.choose h) else 0) = w p
  rw [dite_eq_left hex]
  have hchoice := Classical.choose_spec hex
  apply actual_caller_periodic_values_on_band_fibre Gamma F hs hd z hz c hc delta hfrontier
    lo hi hwidth w hp _ p hchoice.1 hpr
  have he := congrArg (fun q : Space K C => q.val) hchoice.2
  rw [projection_val_of_mem K C base _ (hsub ⟨_, ⟨hchoice.1, mem_univ _⟩, rfl⟩),
    projection_val_of_mem K C base _ (hsub ⟨p, ⟨hpr, mem_univ _⟩, rfl⟩)] at he
  exact he

end WP.V5.Stage1.FermiCollar
