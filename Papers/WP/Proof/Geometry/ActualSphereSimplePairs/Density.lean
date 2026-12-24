import Papers.WP.Proof.Geometry.ActualSphereSimplePairs.Histogram
import Papers.WP.Proof.Coefficients.V5SphereInherited.Shifted
import Papers.WP.Proof.Spectral.ActualCuspDenseEndpoint.CriticalPlanarDensity
import Papers.WP.Proof.Coefficients.V5BoundaryGraphCoefficient.LiteralIdentification

/-! Complete actual sphere disjoint-pair density at scale n².
The ALL-cusp convolution is evaluated before taking the limit. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Classical Topology BigOperators
universe u v w z
namespace WP.V5.SphereSimple
open Set Filter WP.External WP.Task2.CoefficientsWindows
open WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.ActualBoundaryGraph
open WP.V5.Stage1.RegularizedHeat.CuspDenseLimit WP.V5.SphereInherited
open WP.V5.CoefficientsVolume.PlanarCap WP.V5.Local.SphereFamily
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)

def pairDensity (n : ℕ) (x : Fin 2 → ℝ) : ℝ :=
  (∑ o : T.Orbit 0 n 2, (T.coefficient o).toReal*(T.cut o).volumeProduct G x)/
    cuspVolume G 0 n/(n : ℝ)^2

theorem actual_sphere_pair_normalization (n : ℕ) (hn : 5 ≤ n)
    (x : Fin 2 → ℝ) (hx : ∀ e, 0 ≤ x e) :
    pairDensity T n x = ((2*Real.pi^2)^2)⁻¹*
      (PowerSeries.coeff n (boundarySeries P G 0 2 x*
        capProductSeries P G 2 (fun _ => 1) (fun e _ => x e))/
          realCoeff (iteratedDeriv 1 (Phi P 0)) (n-1)/(n : ℝ)) := by
  have hs : WP.Stable 0 n := by unfold WP.Stable; omega
  have hp : (2*Real.pi^2 : ℝ) ≠ 0 := by positivity
  have hv : cuspVolume G 0 n ≠ 0 :=
    (WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G 0 n hs (by omega)).ne'
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast (show n≠0 by omega)
  have hf : (n.factorial : ℝ)=(n : ℝ)*((n-1).factorial : ℝ) := by
    have h : n.factorial=n*(n-1).factorial := by
      cases n with
      | zero => omega
      | succ n => simp only [Nat.factorial_succ,Nat.add_sub_cancel]
    exact_mod_cast h
  have hd : WP.dimension 0 n=n-5+2 := by unfold WP.dimension; omega
  unfold pairDensity
  rw [actual_sphere_two_edge_coefficient_kernel G T x hx,
    parent_coefficient_geometric P G 0 n (by omega) hs,hd,pow_add,hf]
  simp only [capProductSeries,Fin.prod_univ_two,mul_assoc]
  field_simp [hp,hv,hnr]

theorem actual_sphere_pair_density_uniform (W : ℝ) (hW : 0 ≤ W) :
    TendstoUniformlyOn (fun n => pairDensity T n)
      (fun x : Fin 2 → ℝ => criticalPlanarDensity P G (x 0)*criticalPlanarDensity P G (x 1))
      atTop (Icc (0 : Fin 2 → ℝ) (fun _ => W)) := by
  let embed (x : Fin 2 → ℝ) : (Fin 2 → ℝ) × (Fin 2 → Fin 1 → ℝ) :=
    (x,fun e _ => x e)
  have hu := (actual_shifted_sphere_mixed_uniform P G 0 2 W hW).comp embed
  have hb := hu.mono (show Icc (0 : Fin 2 → ℝ) (fun _ => W) ⊆
      embed ⁻¹' {x | (∀ i, x.1 i ∈ Icc (0 : ℝ) W) ∧
        (∀ i j, x.2 i j ∈ Icc (0 : ℝ) W)} from
    fun _ hx => ⟨fun i => ⟨hx.1 i,hx.2 i⟩,fun i _ => ⟨hx.1 i,hx.2 i⟩⟩)
  have ht := (Real.uniformContinuous_const_mul (x:=((2*Real.pi^2)^2)⁻¹)).comp_tendstoUniformlyOn hb
  have hc := ht.congr_right (g:=fun x : Fin 2 → ℝ =>
      criticalPlanarDensity P G (x 0)*criticalPlanarDensity P G (x 1)) (fun x hx => by
    have hcap := actual_cap_product_is_planar_closed P G 2 (fun _ => 1) (fun _ => rfl)
      (fun e _ => x e) (fun e _ => hx.1 e) xCritical
      ⟨Analysis.xCritical_pos_parameter.le,le_rfl⟩
    dsimp only [Function.comp_apply,embed]
    rw [hcap,Fin.prod_univ_two,Fin.prod_univ_two]
    simp only [criticalPlanarDensity]
    norm_num only [Int.natCast_zero,zero_sub,zpow_neg,zpow_ofNat]
    field_simp)
  apply hc.congr
  filter_upwards [eventually_ge_atTop (5 : ℕ)] with n hn
  intro x hx
  simpa only [Function.comp_apply,embed,Nat.sub_zero] using
    (actual_sphere_pair_normalization T n hn x hx.1).symm

end WP.V5.SphereSimple
