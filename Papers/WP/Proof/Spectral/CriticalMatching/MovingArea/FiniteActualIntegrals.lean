import Papers.WP.Proof.Spectral.CriticalMatching.MovingArea.FinitePartitionCharts
import Papers.WP.Proof.Spectral.CriticalMatching.MovingArea.MovingQuotientCharts
import Papers.WP.Proof.Spectral.CriticalMatching.MarkedQuotientTransport.ActualLaplacianDescent

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace WP.V5.Stage1.MovingArea
open Set MeasureTheory
open WP.Geometry.HyperbolicModel
open WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.MarkedQuotientTransport
open scoped UpperHalfPlane MatrixGroups ComplexConjugate InnerProductSpace

/-- The genuine raw residual vanishes off the original raw state's closed
support, since the actual Laplacian is local. -/
theorem actual_residual_off_support (Γ : Subgroup SL(2,ℝ))
    (u v : ActualPDE.Surface Γ → ℂ)
    (hd : ∀ z, ActualPDE.positiveHyperbolicExpression Γ u z=v (OrbitSurface.projection Γ z))
    (β : ℝ) (x : ActualPDE.Surface Γ) (hx : x∉tsupport u) : v x-(β:ℂ)*u x=0 := by
  obtain ⟨z,rfl⟩ := (OrbitSurface.isOpenQuotientMap_projection Γ).surjective x
  rw [←hd z,positive_expression_off_support Γ u z hx,image_eq_zero_of_notMem_tsupport hx]
  simp

/-- Finite chart assembly for the literal actual residual. Integrability is
proved from its actual L² functions, including on an infinite-area model. -/
theorem actual_residual_mass_finite_sum (Γ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (u v : ActualPDE.Surface Γ → ℂ)
    (hu : MemLp u 2 (ActualPDE.surfaceArea Γ))
    (hv : MemLp v 2 (ActualPDE.surfaceArea Γ))
    (hd : ∀ z, ActualPDE.positiveHyperbolicExpression Γ u z=v (OrbitSurface.projection Γ z))
    (β : ℝ) {m : ℕ} (E : Fin m → Set (ActualPDE.Surface Γ))
    (hm : ∀ i, MeasurableSet (E i)) (he : Pairwise (fun i j => Disjoint (E i) (E j)))
    (hs : tsupport u ⊆ ⋃ i,E i) :
    (∫ x, ‖v x-(β:ℂ)*u x‖^2 ∂ActualPDE.surfaceArea Γ)=
      ∑ i, ∫ x in E i, ‖v x-(β:ℂ)*u x‖^2 ∂ActualPDE.surfaceArea Γ := by
  have hi : Integrable (fun x => ‖v x-(β:ℂ)*u x‖^2) (ActualPDE.surfaceArea Γ) :=
    (hv.sub (hu.const_smul (β:ℂ))).integrable_norm_pow (by decide : (2:ℕ)≠0)
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero (s := ⋃ i,E i)
    (fun x hx => by rw [actual_residual_off_support Γ u v hd β x (fun hu => hx (hs hu))];simp)]
  exact integral_iUnion_fintype hm he (fun _ => hi.integrableOn)

/-- The SAME descended companion belongs to the SAME actual closed
Laplacian graph; no separate operator-identification field is introduced. -/
theorem actual_compact_descended_pair_in_closed_graph (Γ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (u v : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable Γ u)
    (hv : MemLp v 2 (ActualPDE.surfaceArea Γ)) (hc : HasCompactSupport u)
    (hd : ∀ z, ActualPDE.positiveHyperbolicExpression Γ u z=v (OrbitSurface.projection Γ z)) :
    (hu.2.toLp u,hv.toLp v)∈ActualOperator.closedDifferentialGraph Γ := by
  apply subset_closure
  apply Submodule.subset_span
  exact ⟨u,v,hu,hv,hc,hd,rfl,rfl⟩

/-- Exact equality with the ACTUAL L² norm. There is no non-integrable
Bochner default-zero branch because the raw function is in L². -/
theorem norm_toLp_sq_eq_integral {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℂ) (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖^2=∫ x, ‖f x‖^2 ∂μ := by
  have hi := L2.integrable_inner (𝕜 := ℂ) (hf.toLp f) (hf.toLp f)
  calc
    ‖hf.toLp f‖^2 = Complex.re ⟪hf.toLp f,hf.toLp f⟫_ℂ :=
      by rw [inner_self_eq_norm_sq_to_K]; norm_cast
    _ = ∫ x, Complex.re ⟪hf.toLp f x,hf.toLp f x⟫_ℂ ∂μ := by
      rw [L2.inner_def]
      exact (integral_re hi).symm
    _ = ∫ x, ‖f x‖^2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [hf.coeFn_toLp] with x hx
      rw [hx,inner_self_eq_norm_sq_to_K]
      norm_cast

/-- Taking a square root transfers genuine integrated residual continuity to
its actual L² norm, while retaining the same raw functions and area family. -/
theorem actual_residual_norm_continuous {J : Set ℝ}
    (Γ : J → Subgroup SL(2,ℝ))
    [∀ s, DiscreteTopology (Γ s)] [∀ s, IsCancelSMul (Γ s) ℍ]
    (u v : ∀ s, ActualPDE.Surface (Γ s) → ℂ)
    (hu : ∀ s, MemLp (u s) 2 (ActualPDE.surfaceArea (Γ s)))
    (hv : ∀ s, MemLp (v s) 2 (ActualPDE.surfaceArea (Γ s))) (β : ℝ → ℝ)
    (hc : Continuous (fun s : J => ∫ x, ‖v s x-(β s.val:ℂ)*u s x‖^2
      ∂ActualPDE.surfaceArea (Γ s))) :
    Continuous (fun s : J => ‖((hv s).sub ((hu s).const_smul (β s.val:ℂ))).toLp
      (fun x => v s x-(β s.val:ℂ)*u s x)‖) := by
  convert Real.continuous_sqrt.comp hc using 1
  funext s
  change _ = Real.sqrt (∫ x, ‖v s x-(β s.val:ℂ)*u s x‖^2 ∂ActualPDE.surfaceArea (Γ s))
  rw [←norm_toLp_sq_eq_integral _ (fun x => v s x-(β s.val:ℂ)*u s x)
    ((hv s).sub ((hu s).const_smul (β s.val:ℂ))), Real.sqrt_sq (norm_nonneg _)]

end WP.V5.Stage1.MovingArea
