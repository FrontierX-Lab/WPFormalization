import Papers.WP.Proof.RandomGeometry.SphereAnnularFirstMean.Nonnegative
import Papers.WP.Proof.Local.SphereCapBoxLimit.Domination

/-! The ACTUAL original one-edge sphere kernel, divided by the SAME
parent volume and ambient cusp count, with its true critical cap limit. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter
open scoped Classical BigOperators Topology
universe u v
namespace WP.V5.Stage1.SphereMean
open WP.External WP.Task2.CoefficientsWindows
open WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.SphereLimit
variable {P:WP.PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)

def sphereSimpleDensity (n:ℕ)(L:ℝ):ℝ:=
  sphereSimpleKernel G n L/cuspVolume G 0 n/(n:ℝ)

/-- Literal critical physical-waist density at normalization by n. This
is 2π times the original area-normalized criticalAnnularDensity at G.{0,v}. -/
def criticalSimpleDensity (L:ℝ):ℝ:=
  (1/((2*Real.pi^2)*WP.xCritical))*WP.boundaryFactor WP.y₀ L*
    (planarCapSeries P G L WP.xCritical).re

/-- Exact same-parent normalization, for all n≥4. No annular stable-root
interface (which would be unstable at 0,2) is used. -/
theorem sphereSimpleDensity_eq_parent_ratio (n:ℕ)(hn:4≤n)(L:ℝ):
    sphereSimpleDensity G n L=
      (1/(2*(2*Real.pi^2)))*
        (PowerSeries.coeff n
          (boundarySeries P G 0 1 (fun _=>L)*boundarySeries P G 0 1 (fun _=>L))/
          realCoeff (iteratedDeriv 1 (Phi P 0)) (n-1)):=by
  have hs:WP.Stable 0 n:=by change 2<2*0+n;omega
  have hv:=WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G 0 n hs (by omega)
  have hn0:(n:ℝ)≠0:=by exact_mod_cast (show n≠0 by omega)
  have hP:(2*Real.pi^2:ℝ)≠0:=by positivity
  have hf:((n-1).factorial:ℝ)≠0:=by positivity
  have hfac:(n.factorial:ℝ)=(n:ℝ)*((n-1).factorial:ℝ):=by
    have he:n=n-1+1:=by omega
    conv_lhs=>rw [he,Nat.factorial_succ]
    rw [Nat.cast_mul]
    congr 1
    exact_mod_cast he.symm
  have hd:WP.dimension 0 n=n-3:=by dsimp only [WP.dimension];omega
  have hp:(2*Real.pi^2)^(n-3)=(2*Real.pi^2)^(n-4)*(2*Real.pi^2):=by
    rw [show n-3=n-4+1 by omega,pow_succ]
  rw [parent_coefficient_geometric P G 0 n (by omega) hs,hd,hp]
  change ((1/2:ℝ)*(2*Real.pi^2)^(n-4)*(n.factorial:ℝ)*
    PowerSeries.coeff n (boundarySeries P G 0 1 (fun _=>L)*boundarySeries P G 0 1 (fun _=>L)))/
      cuspVolume G 0 n/(n:ℝ)=_
  rw [hfac]
  field_simp [hv.ne',hn0,hP,hf]

/-- The actual normalized kernel limit at every original physical waist,
including zero. This uses the proved full cap convolution, not a supplied
numerator sequence or large-genus density formula. -/
theorem sphereSimpleDensity_tendsto (R:ℝ)(hR:0≤R)(L:ℝ)(hL:L∈Icc (0:ℝ) R):
    Tendsto (fun n:ℕ=>sphereSimpleDensity G n L) atTop (𝓝 (criticalSimpleDensity G L)):=by
  have hc:=actual_shifted_degree_one_convolution P G 2 0 R hR (fun _=>L) (fun _=>hL)
  have hu:(Finset.univ:Finset (Fin 2))={0,1}:=by decide
  have he:(∑i:Fin 2,WP.boundaryFactor WP.y₀ L*
      ∏q∈Finset.univ.erase i,(planarCapSeries P G L WP.xCritical).re)=
      2*WP.boundaryFactor WP.y₀ L*(planarCapSeries P G L WP.xCritical).re:=by
    simp only [hu]
    norm_num
    ring
  simp only [Nat.sub_zero,Fin.prod_univ_two,he,Nat.cast_zero,zero_sub,zpow_neg_one] at hc
  have ht:=hc.const_mul (1/(2*(2*Real.pi^2)))
  have hlim:(1/(2*(2*Real.pi^2)))*
      (WP.xCritical⁻¹*(2*WP.boundaryFactor WP.y₀ L*(planarCapSeries P G L WP.xCritical).re))=
      criticalSimpleDensity G L:=by
    change _=(1/((2*Real.pi^2)*WP.xCritical))*WP.boundaryFactor WP.y₀ L*(planarCapSeries P G L WP.xCritical).re
    ring
  rw [hlim] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (4:ℕ)] with n hn
  exact (sphereSimpleDensity_eq_parent_ratio G n hn L).symm

/-- ONE actual-kernel envelope before ALL large n and ALL physical L in
the fixed compact box. It can be consumed with integrable L*q(L), even
when q itself is unbounded near zero. -/
theorem sphereSimpleDensity_uniform_box_bound (R:ℝ)(hR:0≤R):
    ∃C:ℝ,0<C ∧∃N:ℕ,∀n:ℕ,N≤n→∀L∈Icc (0:ℝ) R,|sphereSimpleDensity G n L|≤C:=by
  obtain ⟨B,hB,N,hN⟩:=actual_shifted_product_box_bound P G 2 0 R hR
  have hQ:0<(1/(2*(2*Real.pi^2)):ℝ):=by positivity
  refine ⟨(1/(2*(2*Real.pi^2)))*B,mul_pos hQ hB,max 4 N,?_⟩
  intro n hn L hL
  rw [sphereSimpleDensity_eq_parent_ratio G n ((le_max_left 4 N).trans hn) L,abs_mul,abs_of_pos hQ]
  have hh:=hN n ((le_max_right 4 N).trans hn) (fun _=>L) (fun _=>hL)
  simp only [Nat.sub_zero,Fin.prod_univ_two] at hh
  exact mul_le_mul_of_nonneg_left hh hQ.le

end WP.V5.Stage1.SphereMean
