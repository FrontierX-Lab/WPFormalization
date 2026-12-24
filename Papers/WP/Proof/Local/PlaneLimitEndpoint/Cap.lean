import Papers.WP.Proof.Geometry.PositivePlanarFirstMoment.SingleCap
import Papers.WP.Proof.Geometry.PositivePlanarFirstMoment.DensityLimit
import Papers.WP.Proof.Analysis.ChainParameterProfile
import Papers.WP.Proof.Analysis.VolumeProfileRegular

set_option autoImplicit false
noncomputable section
open scoped BigOperators Topology
universe u v
namespace WP.V5.Local.PlaneEndpoint
open Set Filter WP.External WP.RandomGeometry WP.Task2.CoefficientsWindows
open WP.V5.CoefficientsVolume.PlanarCap

/-- The literal SAME-G planar cap has a quadratic zero, uniformly on the
entire physical length box, including length zero. -/
theorem planar_cap_quadratic_bound (P : WP.PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) (L0 : ℝ) :
    ∃C : ℝ, 0<C ∧ ∀L∈Icc (0:ℝ) L0, ∀x∈Ico (0:ℝ) xCritical,
      0≤(planarCapSeries P G L x).re ∧
      (planarCapSeries P G L x).re≤C*x^2 := by
  let M : ℕ→ℝ := fun j => Real.exp (L0/2)*primitivePlanarWeight P (j+2)*xCritical^j
  have hxc : 0<xCritical := WP.Analysis.xCritical_pos_parameter
  have hs : Summable M := by
    have hh := (cap_majorant_summable P L0 xCritical ⟨hxc.le,le_rfl⟩).div_const (xCritical^2)
    convert hh using 1
    funext j
    dsimp only [M]
    rw [pow_add]
    field_simp
  have hM : ∀j,0≤M j := fun j => by
    dsimp only [M]
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (primitive_planar_weight_nonneg P j))
      (pow_nonneg hxc.le j)
  have hmass : 0≤∑'j,M j := tsum_nonneg hM
  refine ⟨(∑'j,M j)+1,by linarith,?_⟩
  intro L hL x hx
  have hc := cap_real_hasSum P G L x hL.1 hx
  have ht : ∀j,capCoefficient P G L j*x^(j+2)≤M j*x^2 := by
    intro j
    have hcoef : capCoefficient P G L j≤Real.exp (L0/2)*primitivePlanarWeight P (j+2) :=
      (cap_coefficient_upper P G L hL.1 j).trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [hL.2]))
          (primitive_planar_weight_nonneg P j))
    calc
      _=(capCoefficient P G L j*x^j)*x^2 := by rw [pow_add];ring
      _≤M j*x^2 := mul_le_mul_of_nonneg_right
        (mul_le_mul hcoef (pow_le_pow_left₀ hx.1 hx.2.le j)
          (pow_nonneg hx.1 j)
          (mul_nonneg (Real.exp_pos _).le (primitive_planar_weight_nonneg P j))) (sq_nonneg x)
  refine ⟨?_,?_⟩
  · rw [←hc.tsum_eq]
    exact tsum_nonneg (fun j => mul_nonneg (cap_coefficient_nonneg P G L j) (pow_nonneg hx.1 _))
  · have hh := hc.summable.tsum_le_tsum ht (hs.mul_right (x^2))
    rw [hc.tsum_eq,tsum_mul_right] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (show (∑'j,M j)≤(∑'j,M j)+1 by linarith) (sq_nonneg x))

/-- The actual degree-one cap product inherits one quadratic factor per
cap. Empty products are kept, with their original value one. -/
theorem actual_cap_product_quadratic_bound (P : WP.PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) (L0 : ℝ) :
    ∃C : ℝ,0<C ∧ ∀(b:ℕ)(p:Fin b→ℕ)(_hp:∀i,p i=1)
      (L:∀i,Fin (p i)→ℝ), (∀i t,L i t∈Icc (0:ℝ) L0)→
      ∀x∈Ico (0:ℝ) xCritical,
        0≤WP.V5.Stage1.ActualBoundaryGraph.capProductValue P G b p L x ∧
        WP.V5.Stage1.ActualBoundaryGraph.capProductValue P G b p L x≤C^b*x^(2*b) := by
  obtain ⟨C,hC,hcap⟩:=planar_cap_quadratic_bound P G L0
  refine ⟨C,hC,?_⟩
  intro b p hp L hL x hx
  rw [WP.V5.Stage1.CapFunctional.actual_cap_product_is_planar P G b p hp L
    (fun i t=>(hL i t).1) x hx]
  constructor
  · exact Finset.prod_nonneg (fun i _=>(hcap _ (hL i _) x hx).1)
  · calc
      _≤∏_i:Fin b,C*x^2:=Finset.prod_le_prod₀
        (fun i _=>(hcap _ (hL i _) x hx).1)
        (fun i _=>(hcap _ (hL i _) x hx).2)
      _=C^b*x^(2*b):=by simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_pow,←pow_mul]

/-- The true physical saddle tends to zero from positive densities. -/
theorem physical_saddle_tendsto_zero :
    Tendsto (fun lam:ℝ=>XR (densityY lam)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hd:= (WP.Analysis.chain_densityY_continuousOn 0 (show (0:ℝ)∈Ici 0 by simp)).tendsto
  have hd0:Tendsto densityY (𝓝[>] (0:ℝ)) (𝓝 0):=by
    simpa only [WP.Analysis.volume_profile_densityY_zero] using
      hd.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  simpa only [WP.XR_zero,Function.comp_def] using WP.XR_continuous.continuousAt.tendsto.comp hd0

/-- Actual one-edge limiting density, with its original λ/(P*x) factor:
the literal cap cancels the apparent pole uniformly in physical length. -/
theorem positive_planar_density_small (P : WP.PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) (L0 : ℝ) :
    ∃B:ℝ,0<B ∧ ∀lam:ℝ,0<lam→∀L∈Icc (0:ℝ) L0,
      0≤WP.V5.Stage1.PositivePlanar.positivePlanarDensity P G lam L ∧
      WP.V5.Stage1.PositivePlanar.positivePlanarDensity P G lam L≤B*lam*XR (densityY lam) := by
  obtain ⟨C,hC,hcap⟩:=planar_cap_quadratic_bound P G L0
  obtain ⟨D,hD,hbound⟩:=WP.boundaryFactor_uniform_compact_bound L0
  refine ⟨C*D/(2*Real.pi^2),by positivity,?_⟩
  intro lam hlam L hL
  have hx:= (WP.Analysis.physicalDensitySaddle_spec (lam/2) (by positivity)).1
  rw [show 2*(lam/2)=lam by ring] at hx
  have hY: densityY lam∈Icc (0:ℝ) y₀ := by
    have hh:=(WP.Analysis.densityY_spec lam hlam.le).1
    exact ⟨hh.1,hh.2.le⟩
  have hxp:0<XR (densityY lam):=hx.1
  have hq:0≤lam/((2*Real.pi^2)*XR (densityY lam)):=by positivity
  have hk:=hcap L hL (XR (densityY lam)) ⟨hx.1.le,hx.2⟩
  have hb:=hbound _ hY L hL
  have hbpos:=WP.boundaryFactor_pos (densityY lam) L
  unfold WP.V5.Stage1.PositivePlanar.positivePlanarDensity
  constructor
  · exact mul_nonneg (mul_nonneg hq hbpos.le) hk.1
  · calc
      _≤lam/((2*Real.pi^2)*XR (densityY lam))*D*(C*XR (densityY lam)^2):=
        mul_le_mul (mul_le_mul_of_nonneg_left hb hq) hk.2 hk.1 (mul_nonneg hq hD.le)
      _=C*D/(2*Real.pi^2)*lam*XR (densityY lam):=by field_simp

end WP.V5.Local.PlaneEndpoint
