import Papers.WP.Proof.Spectral.NormalWeakH1RealForm.MassBasis
import Papers.WP.Proof.Spectral.NormalWeakH1.Source

noncomputable section
set_option autoImplicit false
open Set MeasureTheory Finset
open scoped Topology
namespace WP.V5.Spectral.WeakRealForm
open WP.V5.MeasuredGeometry WP.V5.Geometry.ConformalNormal WP.V5.Spectral.NetLowCount
open WP.V5.Spectral.NormalWeakH1 WP.V5.Stage1.FermiCollar.ClassicalTargets

/-- Linear derivative representatives induce the SAME L2 cotangent component. -/
def componentMap {E : Type*} [AddCommGroup E] [Module ℝ E]
    (X : ProperPointedMeasured) (G : ConformalRealization X)
    (D : E→ₗ[ℝ](ℕ→Plane→ℝ))
    (hM : ∀ v, MemLp (weakComponent X G (D v)) 2 X.measure) : E→ₗ[ℝ]SurfaceL2 X where
  toFun v := (hM v).toLp (weakComponent X G (D v))
  map_add' v w := by
    apply Lp.ext
    filter_upwards [(hM (v+w)).coeFn_toLp,
      Lp.coeFn_add ((hM v).toLp _) ((hM w).toLp _),(hM v).coeFn_toLp,(hM w).coeFn_toLp] with x hv ha h1 h2
    rw [hv,ha]
    simp only [Pi.add_apply,h1,h2]
    dsimp only [weakComponent]
    simp only [map_add,Pi.add_apply,add_div]
  map_smul' a v := by
    apply Lp.ext
    filter_upwards [(hM (a • v)).coeFn_toLp,
      Lp.coeFn_smul a ((hM v).toLp _),(hM v).coeFn_toLp] with x hv ha h1
    simp only [RingHom.id_apply]
    rw [hv,ha]
    simp only [Pi.smul_apply,h1]
    dsimp only [weakComponent]
    simp only [map_smul,Pi.smul_apply,smul_eq_mul]
    ring

/-- Actual weak gradient, without an independent quadratic-form field. -/
def gradientMap {E : Type*} [AddCommGroup E] [Module ℝ E]
    (X : ProperPointedMeasured) (G : ConformalRealization X)
    (Dx Dy : E→ₗ[ℝ](ℕ→Plane→ℝ))
    (hx : ∀ v, MemLp (weakComponent X G (Dx v)) 2 X.measure)
    (hy : ∀ v, MemLp (weakComponent X G (Dy v)) 2 X.measure) : E→ₗ[ℝ]GradientL2 X where
  toFun v := gradientLpPair X (componentMap X G Dx hx v) (componentMap X G Dy hy v)
  map_add' v w := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [gradientLpPair,map_add,PiLp.add_apply]
  map_smul' a v := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [gradientLpPair,map_smul,PiLp.smul_apply]

theorem norm_massMap_sq (X : ProperPointedMeasured) (T : Submodule ℝ (X→ℝ))
    (hM : ∀ f : T, MemLp f.val 2 X.measure) (v : T) :
    ‖massMap X.measure T hM v‖^2=∫ x, (v.val x)^2 ∂X.measure := by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(hM v).coeFn_toLp] with x hx
  change inner ℝ ((hM v).toLp v.val x) ((hM v).toLp v.val x)=(v.val x)^2
  rw [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs,hx]

theorem norm_gradientMap_sq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (X : ProperPointedMeasured) (G : ConformalRealization X)
    (Dx Dy : E→ₗ[ℝ](ℕ→Plane→ℝ))
    (hx : ∀ v, MemLp (weakComponent X G (Dx v)) 2 X.measure)
    (hy : ∀ v, MemLp (weakComponent X G (Dy v)) 2 X.measure) (v : E) :
    ‖gradientMap X G Dx Dy hx hy v‖^2=weakEnergy X G (Dx v) (Dy v) := by
  change ‖gradientLpPair X (componentMap X G Dx hx v) (componentMap X G Dy hy v)‖^2=_
  rw [gradientLpPair_norm_sq]
  have hh (d : ℕ→Plane→ℝ) (hm : MemLp (weakComponent X G d) 2 X.measure) :
      ‖hm.toLp (weakComponent X G d)‖^2=∫ x, (weakComponent X G d x)^2 ∂X.measure := by
    rw [←real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hm.coeFn_toLp] with x hx
    rw [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs,hx]
  change ‖(hx v).toLp _‖^2+‖(hy v).toLp _‖^2=_
  rw [hh _ (hx v),hh _ (hy v),←integral_add (hx v).integrable_sq (hy v).integrable_sq]
  rfl

/-- A linear map commutes with the original finite coefficient synthesis. -/
theorem linearMap_synthesis {I E H : Type*} [Fintype I]
    [AddCommGroup E] [Module ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (L : E→ₗ[ℝ]H) (v : I→E) (c : EuclideanSpace ℝ I) :
    L (∑ i : I, c i • v i)=finiteSynthesis (fun i=>L (v i)) c := by
  simp only [map_sum,map_smul,finiteSynthesis_apply]

end WP.V5.Spectral.WeakRealForm
