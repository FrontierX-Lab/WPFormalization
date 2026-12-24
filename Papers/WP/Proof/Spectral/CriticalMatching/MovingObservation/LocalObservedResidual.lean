import Papers.WP.Proof.Spectral.CriticalMatching.MovingObservation.MovingBandObservation
import Papers.WP.Proof.Spectral.CriticalMatching.Trials.LiftLinearity

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace WP.V5.Stage1.MovingObservation
open Set MeasureTheory Filter
open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.CuspObservation WP.V5.Stage1.MovingArea WP.V5.Stage1.CriticalTrials
open scoped UpperHalfPlane MatrixGroups
open scoped _root_.Topology

/-- The local renormalization step for GENUINE actual raw states. The two
continuity inputs are precisely the preceding proved OWN global-residual and
actual-band-observation conclusions. Only the FIXED base state's observation
and residual are prescribed. No neighborhood error bound is a premise.
All output states are explicitly the same actual raw states divided by their
actual complex observations; their supports only shrink. -/
theorem renormalized_actual_trials_near_base {J : Set ℝ}
    (Γ : J → Subgroup SL(2,ℝ))
    [∀ s,DiscreteTopology (Γ s)] [∀ s,IsCancelSMul (Γ s) ℍ]
    (A : ∀ s,Set (ActualPDE.Surface (Γ s))) (hA : ∀ s,MeasurableSet (A s))
    (hfin : ∀ s,ActualPDE.surfaceArea (Γ s) (A s)≠⊤)
    (u v : ∀ s,ActualPDE.Surface (Γ s) → ℂ)
    (hu : ∀ s,ActualPDE.IsSmoothSquareIntegrable (Γ s) (u s))
    (hv : ∀ s,MemLp (v s) 2 (ActualPDE.surfaceArea (Γ s)))
    (hcu : ∀ s,HasCompactSupport (u s))
    (hd : ∀ s z,ActualPDE.positiveHyperbolicExpression (Γ s) (u s) z=
      v s (OrbitSurface.projection (Γ s) z)) (β : ℝ → ℝ)
    (hObs : Continuous (fun s : J => inner ℂ
      (normalizedObservationL2 (Γ s) (A s) (hA s) (hfin s)) ((hu s).2.toLp (u s))))
    (hRes : Continuous (fun s : J => ‖(hv s).toLp (v s)-(β s.val:ℂ) • (hu s).2.toLp (u s)‖))
    (s₀ : J) (ζ : ℝ)
    (hObs₀ : inner ℂ (normalizedObservationL2 (Γ s₀) (A s₀) (hA s₀) (hfin s₀))
      ((hu s₀).2.toLp (u s₀))=1)
    (hRes₀ : ‖(hv s₀).toLp (v s₀)-(β s₀.val:ℂ) • (hu s₀).2.toLp (u s₀)‖<ζ) :
    ∃ (f g : ∀ s,ActualPDE.Surface (Γ s) → ℂ)
      (hF : ∀ s,ActualPDE.IsSmoothSquareIntegrable (Γ s) (f s))
      (hG : ∀ s,MemLp (g s) 2 (ActualPDE.surfaceArea (Γ s))),
      (∀ s,HasCompactSupport (f s) ∧ tsupport (f s) ⊆ tsupport (u s) ∧
        f s=(inner ℂ (normalizedObservationL2 (Γ s) (A s) (hA s) (hfin s))
          ((hu s).2.toLp (u s)))⁻¹ • u s ∧
        g s=(inner ℂ (normalizedObservationL2 (Γ s) (A s) (hA s) (hfin s))
          ((hu s).2.toLp (u s)))⁻¹ • v s ∧
        (∀ z,ActualPDE.positiveHyperbolicExpression (Γ s) (f s) z=
          g s (OrbitSurface.projection (Γ s) z)) ∧
        ((hF s).2.toLp (f s),(hG s).toLp (g s))∈ActualOperator.closedDifferentialGraph (Γ s)) ∧
      ∃ V : Set J,IsOpen V ∧ s₀∈V ∧ ∀ s∈V,
        inner ℂ (normalizedObservationL2 (Γ s) (A s) (hA s) (hfin s)) ((hF s).2.toLp (f s))=1 ∧
        inner ℂ ((hF s).2.toLp (f s)) (normalizedObservationL2 (Γ s) (A s) (hA s) (hfin s))=1 ∧
        ‖(hG s).toLp (g s)-(β s.val:ℂ) • (hF s).2.toLp (f s)‖<ζ := by
  let c := fun s : J => inner ℂ (normalizedObservationL2 (Γ s) (A s) (hA s) (hfin s))
    ((hu s).2.toLp (u s))
  let r := fun s : J => ‖(hv s).toLp (v s)-(β s.val:ℂ) • (hu s).2.toLp (u s)‖
  let f := fun (s : J) (x : ActualPDE.Surface (Γ s)) => (c s)⁻¹*u s x
  let g := fun (s : J) (x : ActualPDE.Surface (Γ s)) => (c s)⁻¹*v s x
  have hF (s : J) : ActualPDE.IsSmoothSquareIntegrable (Γ s) (f s) :=
    smoothSquareIntegrable_smul (Γ s) (c s)⁻¹ (u s) (hu s)
  have hG (s : J) : MemLp (g s) 2 (ActualPDE.surfaceArea (Γ s)) := (hv s).const_smul (c s)⁻¹
  have hfcompact (s : J) : HasCompactSupport (f s) :=
    HasCompactSupport.smul_left (f := fun _ => (c s)⁻¹) (hcu s)
  have hfsub (s : J) : tsupport (f s) ⊆ tsupport (u s) :=
    tsupport_smul_subset_right (fun _ => (c s)⁻¹) (u s)
  have hdesc (s : J) (z : ℍ) : ActualPDE.positiveHyperbolicExpression (Γ s) (f s) z=
      g s (OrbitSurface.projection (Γ s) z) := by
    rw [actual_positive_expression_const_smul (Γ s) (u s) (hu s).1 (c s)⁻¹ z,hd]
  have hc₀ : c s₀=1 := hObs₀
  have hne₀ : c s₀≠0 := by rw [hc₀];exact one_ne_zero
  have hproduct : ContinuousAt (fun s : J => ‖(c s)⁻¹‖*r s) s₀ :=
    ((hObs.continuousAt.inv₀ hne₀).norm).mul hRes.continuousAt
  have hp₀ : ‖(c s₀)⁻¹‖*r s₀<ζ := by simpa only [hc₀,inv_one,norm_one,one_mul] using hRes₀
  have hneOpen : IsOpen {s : J | c s≠0} := isOpen_ne.preimage hObs
  have hneEvent : ∀ᶠ s in 𝓝 s₀,c s≠0 := hneOpen.mem_nhds hne₀
  have hgood : ∀ᶠ s in 𝓝 s₀,c s≠0 ∧ ‖(c s)⁻¹‖*r s<ζ :=
    hneEvent.and (hproduct.eventually_lt_const hp₀)
  obtain ⟨V,hVsub,hVo,hV₀⟩ := mem_nhds_iff.mp hgood
  refine ⟨f,g,hF,hG,?_,V,hVo,hV₀,?_⟩
  · intro s
    exact ⟨hfcompact s,hfsub s,rfl,rfl,hdesc s,
      actual_compact_descended_pair_in_closed_graph (Γ s) (f s) (g s) (hF s) (hG s) (hfcompact s) (hdesc s)⟩
  · intro s hs
    obtain ⟨hne,hr⟩ := hVsub hs
    have hObs1 := actual_observation_renormalize (Γ s) (A s) (hA s) (hfin s) (u s) (hu s).2 (c s) rfl hne
    refine ⟨hObs1.1,hObs1.2,?_⟩
    rw [actual_residual_const_smul_norm (Γ s) (u s) (v s) (hu s).2 (hv s) (β s.val) (c s)⁻¹]
    exact hr

end WP.V5.Stage1.MovingObservation
