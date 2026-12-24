import Papers.WP.Proof.Spectral.Supercritical.NestedPlanarOrbits.Allocation
import Papers.WP.Proof.RandomGeometry.GeneralPlanarRemainderBudgets
import Papers.WP.Proof.RandomGeometry.PantsFixedOrderAsymptoticsWindows

/-! The actual orthant/window integral keeps its true rectangular Jacobian,
not the coarser square delta^4 bound. No cut expectation is a premise. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w z
namespace WP.V5.Stage1.NestedPlanarOrbits
open WP.External WP.RandomGeometry WP.V5.Stage1.NestedPlanar MeasureTheory Set
open scoped ENNReal Classical

lemma physical_window_length_lintegral {r:ℕ}(I:Fin r→Set ℝ)
    (hI:∀i,MeasurableSet (I i))(L:ℝ)(hsub:∀i,I i⊆Icc (0:ℝ) L):
    (∫⁻x:Fin r→ℝ in {x|∀i,0≤x i},pantsWindowTest I x*∏i,ENNReal.ofReal (x i))=
      ENNReal.ofReal (pantsWindowWeight r I):=by
  let B:Set (Fin r→ℝ):={x|∀i,x i∈I i}
  let f: (Fin r→ℝ)→ℝ≥0∞:=fun x=>∏i,ENNReal.ofReal (x i)
  have hB:MeasurableSet B:=pants_window_set_measurable I hI
  have hf:(fun x=>pantsWindowTest I x*f x)=B.indicator f:=by
    funext x
    by_cases hx:∀i,x i∈I i <;> simp [pantsWindowTest,Set.indicator,B,hx]
  have hinter:B∩{x|∀i,0≤x i}=B:=by
    apply Set.inter_eq_left.mpr
    intro x hx i
    exact (hsub i (hx i)).1
  change (∫⁻x in {x|∀i,0≤x i},pantsWindowTest I x*f x)=_
  rw [hf,lintegral_indicator hB,Measure.restrict_restrict hB,hinter]
  have hi:IntegrableOn (fun x:Fin r→ℝ=>∏i,x i) B:=
    pants_window_integrable_continuous r I L hsub _ (by fun_prop)
  have hnon:0≤ᵐ[volume.restrict B](fun x:Fin r→ℝ=>∏i,x i):=by
    filter_upwards [ae_restrict_mem hB] with x hx
    exact Finset.prod_nonneg (fun i _=>(hsub i (hx i)).1)
  rw [pantsWindowWeight,ofReal_integral_eq_lintegral_ofReal hi hnon]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hB] with x hx
  exact (ENNReal.ofReal_prod_of_nonneg (fun i _=>(hsub i (hx i)).1)).symm

/-- Integration of a pointwise volume upper bound retains every distinct
physical window and its exact Jacobian. The following actual consumers supply
the bound from their actual cut data, rather than adding it as a field. -/
lemma physical_window_integral_upper {r:ℕ}(V:(Fin r→ℝ)→ℝ)
    (I:Fin r→Set ℝ)(hI:∀i,MeasurableSet (I i))(L B:ℝ)(hB:0≤B)
    (hsub:∀i,I i⊆Icc (0:ℝ) L)(hV:∀x,(∀i,x i∈I i)→V x≤B):
    (∫⁻x:Fin r→ℝ in {x|∀i,0≤x i},
      pantsWindowTest I x*ENNReal.ofReal (V x)*∏i,ENNReal.ofReal (x i))≤
      ENNReal.ofReal (B*pantsWindowWeight r I):=by
  calc
    _≤∫⁻x:Fin r→ℝ in {x|∀i,0≤x i},
        ENNReal.ofReal B*(pantsWindowTest I x*∏i,ENNReal.ofReal (x i)):=by
      apply lintegral_mono
      intro x
      by_cases hx:∀i,x i∈I i
      · simp only [pantsWindowTest,ite_eq_left hx,one_mul]
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hV x hx)) le_rfl
      · simp [pantsWindowTest,hx]
    _=ENNReal.ofReal B*ENNReal.ofReal (pantsWindowWeight r I):=by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,physical_window_length_lintegral I hI L hsub]
    _=_:=by rw [←ENNReal.ofReal_mul hB]

variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G}(T:MulticurveTopology.{u,v,w,z} G H)
    {g n:ℕ}

/-- SAME actual cut, every bounded Borel physical window, and the genuine
product of length/twist integrals. Stability and volume bounds are supplied
internally by the existing T.cut and the proved physical boundary theorem. -/
theorem actual_two_edge_window_integral_upper (o:T.Orbit g n 2)
    (I:Fin 2→Set ℝ)(hI:∀i,MeasurableSet (I i))(delta:ℝ)
    (hsub:∀i,I i⊆Icc (0:ℝ) delta):
    generalPlanarCutWindowIntegral (G:=G) (T.cut o) I≤
      ENNReal.ofReal (Real.exp (2*delta)*(T.cut o).volumeProduct G (fun _=>0)*pantsWindowWeight 2 I):=by
  let B:ℝ:=Real.exp (2*delta)*(T.cut o).volumeProduct G (fun _=>0)
  have hB:0≤B:=mul_nonneg (Real.exp_pos _).le
    (by unfold MulticurveCutData.volumeProduct;exact Finset.prod_nonneg (fun _ _=>ENNReal.toReal_nonneg))
  exact physical_window_integral_upper _ I hI delta B hB hsub
    (fun x hx=>actual_two_edge_boundary_error T o delta x (fun i=>hsub i (hx i)))


end WP.V5.Stage1.NestedPlanarOrbits
