import Papers.WP.Proof.Spectral.CriticalMatching.IsometricTransplant.ActualAreaNorms
import Papers.WP.Proof.Spectral.CriticalMatching.IsometricTransplant.LocalIsometryTransport

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Stage1.IsometricTransplant
open Set MeasureTheory
open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.LocalTrialTransport WP.V5.Stage1.MarkedQuotientTransport WP.V5.Stage1.MovingArea
open scoped UpperHalfPlane MatrixGroups

/-- An actual descended companion is continuous by the actual quotient map,
not by an added regularity field. -/
theorem actual_companion_continuous (Γ : Subgroup SL(2,ℝ))
    (u v : ActualPDE.Surface Γ → ℂ)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (ActualPDE.zeroExtendedLift Γ u) ActualPDE.upperHalfPlaneSet)
    (hd : ∀ z,ActualPDE.positiveHyperbolicExpression Γ u z=v (OrbitSurface.projection Γ z)) : Continuous v := by
  apply (OrbitSurface.continuous_iff Γ v).mpr
  convert actual_positive_expression_continuous Γ u hu using 1
  funext z
  exact (hd z).symm

/-- Locality of the literal actual Laplacian gives the true companion support. -/
theorem actual_companion_tsupport_subset (Γ : Subgroup SL(2,ℝ))
    (u v : ActualPDE.Surface Γ → ℂ)
    (hd : ∀ z,ActualPDE.positiveHyperbolicExpression Γ u z=v (OrbitSurface.projection Γ z)) :
    tsupport v ⊆ tsupport u := by
  apply closure_minimal _ (isClosed_tsupport u)
  intro x hx
  by_contra hn
  obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective Γ x
  exact hx ((hd z).symm.trans (positive_expression_off_support Γ u z hn))

/-- Compact source raw states acquire target domain membership and their
ACTUAL transported PDE companion from normal local isometric geometry.
There is no target operator/error field. Observation and norm transport are
separate already-proved integral equalities. -/
theorem actual_hyperbolic_raw_transport (Γ₀ Γ₁ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ₀] [DiscreteTopology Γ₁] [IsCancelSMul Γ₀ ℍ] [IsCancelSMul Γ₁ ℍ]
    {U : Set (ActualPDE.Surface Γ₀)} {V : Set (ActualPDE.Surface Γ₁)}
    (hV : IsOpen V) (e : U ≃ₜ V) (hLocal : LocalHyperbolicInverse Γ₀ Γ₁ e)
    (u v : ActualPDE.Surface Γ₀ → ℂ)
    (hu : ActualPDE.IsSmoothSquareIntegrable Γ₀ u)
    (hc : HasCompactSupport u) (hs : tsupport u ⊆ U)
    (hd : ∀ z,ActualPDE.positiveHyperbolicExpression Γ₀ u z=v (OrbitSurface.projection Γ₀ z)) :
    let f := transport e (fun x : U => u x.val)
    let g := transport e (fun x : U => v x.val)
    ∃ (hF : ActualPDE.IsSmoothSquareIntegrable Γ₁ f) (hG : MemLp g 2 (ActualPDE.surfaceArea Γ₁)),
      HasCompactSupport f ∧
      (∀ z,ActualPDE.positiveHyperbolicExpression Γ₁ f z=g (OrbitSurface.projection Γ₁ z)) ∧
      (hF.2.toLp f,hG.toLp g)∈ActualOperator.closedDifferentialGraph Γ₁ ∧ tsupport f ⊆ V := by
  let f := transport e (fun x : U => u x.val)
  let g := transport e (fun x : U => v x.val)
  have hrc := restrict_compact u hc hs
  have hcf : HasCompactSupport f := transport_compact e _ hrc
  have hF : ActualPDE.IsSmoothSquareIntegrable Γ₁ f :=
    ⟨local_isometry_transport_smooth Γ₀ Γ₁ e hLocal u hu.1 hc hs,
      actual_transport_memLp Γ₀ Γ₁ hV e _ ((smooth_raw_continuous Γ₀ u hu.1).comp continuous_subtype_val) hrc⟩
  have hvs := actual_companion_tsupport_subset Γ₀ u v hd
  have hcg : HasCompactSupport v := hc.mono' (fun _ hx => hvs (subset_tsupport v hx))
  have hG : MemLp g 2 (ActualPDE.surfaceArea Γ₁) :=
    actual_transport_memLp Γ₀ Γ₁ hV e _ ((actual_companion_continuous Γ₀ u v hu.1 hd).comp continuous_subtype_val)
      (restrict_compact v hcg (hvs.trans hs))
  have hdg := local_isometry_transport_laplacian Γ₀ Γ₁ e hLocal u v hu.1 hc hs hd
  refine ⟨hF,hG,hcf,hdg,actual_compact_descended_pair_in_closed_graph Γ₁ f g hF hG hcf hdg,?_⟩
  intro x hx
  obtain ⟨y,_,rfl⟩ := transport_support e _ hrc hx
  exact y.property

theorem actual_isometric_raw_transport (Γ₀ Γ₁ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ₀] [DiscreteTopology Γ₁] [IsCancelSMul Γ₀ ℍ] [IsCancelSMul Γ₁ ℍ]
    {U : Set (ActualPDE.Surface Γ₀)} {V : Set (ActualPDE.Surface Γ₁)}
    (hV : IsOpen V) (e : U ≃ₜ V) (hLocal : LocalMobiusInverse Γ₀ Γ₁ e)
    (u v : ActualPDE.Surface Γ₀ → ℂ)
    (hu : ActualPDE.IsSmoothSquareIntegrable Γ₀ u)
    (hc : HasCompactSupport u) (hs : tsupport u ⊆ U)
    (hd : ∀ z,ActualPDE.positiveHyperbolicExpression Γ₀ u z=v (OrbitSurface.projection Γ₀ z)) :
    let f := transport e (fun x : U => u x.val)
    let g := transport e (fun x : U => v x.val)
    ∃ (hF : ActualPDE.IsSmoothSquareIntegrable Γ₁ f) (hG : MemLp g 2 (ActualPDE.surfaceArea Γ₁)),
      HasCompactSupport f ∧
      (∀ z,ActualPDE.positiveHyperbolicExpression Γ₁ f z=g (OrbitSurface.projection Γ₁ z)) ∧
      (hF.2.toLp f,hG.toLp g)∈ActualOperator.closedDifferentialGraph Γ₁ ∧ tsupport f ⊆ V :=
  actual_hyperbolic_raw_transport Γ₀ Γ₁ hV e (hLocal.toHyperbolic Γ₀ Γ₁) u v hu hc hs hd

end WP.V5.Stage1.IsometricTransplant
