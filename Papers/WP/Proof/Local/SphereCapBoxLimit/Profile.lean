import Papers.WP.Proof.Local.SphereCapBoxLimit.Shift
import Papers.WP.Proof.Local.SphereCapBoxLimit.Allocation

/-! Pointwise critical limit of the SAME actual genus-zero source
I_f/cap density, including the original ambient area normalization. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
universe u v
open Set Filter
open scoped Topology BigOperators Classical
namespace WP.V5.Stage1.SphereLimit
open WP.External WP.Task2.CoefficientsWindows
open WP.V5.Local WP.V5.ExteriorSource WP.V5.RootFunctional WP.V5.GenuineChildCut
open WP.V5.SourceSlotRealization WP.V5.Stage1.SphereCoefficient
open WP.V5.Stage1.BoundaryGraph WP.V5.Spectral

theorem ambient_sphere_scale_tendsto :
    Tendsto (fun n : ℕ => (n:ℝ)/(2*Real.pi*((n:ℝ)-2))) atTop (𝓝 (1/(2*Real.pi))) := by
  have h := ((tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop)).sub
    (tendsto_const_div_atTop_nhds_zero_nat (2:ℝ))).inv₀ (by norm_num : (1:ℝ)-0≠0)
  have hlim := h.div_const (2*Real.pi)
  simp only [sub_zero,inv_one] at hlim
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop (3:ℕ)] with n hn
  have hn0 : (n:ℝ)≠0 := by exact_mod_cast (by omega : n≠0)
  have hn2 : (n:ℝ)-2≠0 := by
    have hr : (3:ℝ)≤n := by exact_mod_cast hn
    linarith
  field_simp [hn0,hn2,Real.pi_ne_zero]

/-- The actual original spherical root kernel, not an arbitrary numerator.
The source shift a=0, every physical cap and original 2π(n−2) area factor
are kept. A first genuine allocation supplies the pattern's spherical
shape; all sufficiently large n allocations are constructed internally. -/
theorem actual_spherical_profile_density_limit {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) {k n0 a : ℕ}
    (p : SlotPattern k) (E0 : ExteriorAllocation p 0 n0 0 a)
    (F : WP.V5.RawFibre.FibreFamily G) (hr : WP.Stable 0 (a+k))
    (y : PositiveLengths (Fintype.card p.Edge))
    (R : ℝ) (hR : 0≤R) (j : ℕ) (hj : 0<j)
    (f : WP.V5.RawFibre.BorelWindowTest R j) :
    Tendsto (fun n : ℕ => literalExteriorKernel (n:=n) p F 0 0 a hr y R hR j hj f/
      (2*Real.pi*((n:ℝ)-2))) atTop
      (𝓝 (((1/(2*Real.pi))*((2*Real.pi^2)^(-(k:ℤ))/(a.factorial:ℝ)*
          (normalizedFunctional 0 a k (rootIntegralAt p F 0 a hr y R hR j hj f)*(∏e,y.val e))))*
        (WP.xCritical^((a:ℤ)-1)*∑i : Fin k,
          WP.boundaryFactor WP.y₀ (p.slotLengths (fun e => y.val (edgeLab p e)) i)*
          ∏q∈Finset.univ.erase i,
            (planarCapSeries P G (p.slotLengths (fun e => y.val (edgeLab p e)) q) WP.xCritical).re))) := by
  let L : Fin k→ℝ := p.slotLengths (fun e => y.val (edgeLab p e))
  let W := ∑i : Fin k,|L i|
  have hW : 0≤W := Finset.sum_nonneg fun i _ => abs_nonneg (L i)
  have hL (i : Fin k) : L i∈Icc (0:ℝ) W := by
    have hp : 0<L i := by
      dsimp only [L]
      rw [source_slot_length p (fun _ => 0) (fun t : Fin 0 => Fin.elim0 t)]
      exact y.property _
    exact ⟨hp.le,(le_abs_self _).trans
      (Finset.single_le_sum (fun i _ => abs_nonneg (L i)) (Finset.mem_univ i))⟩
  let C := (2*Real.pi^2)^(-(k:ℤ))/(a.factorial:ℝ)*
    (normalizedFunctional 0 a k (rootIntegralAt p F 0 a hr y R hR j hj f)*(∏e,y.val e))
  have h := (ambient_sphere_scale_tendsto.mul_const C).mul
    (actual_shifted_degree_one_convolution P G k a W hW L hL)
  apply h.congr'
  filter_upwards [eventually_ge_atTop (max 3 (a+2*k))] with n hn
  obtain ⟨E⟩ := exists_spherical_allocation_of_large_cusps p E0 n (by omega)
  have hs : WP.Stable 0 n := by change 2<2*0+n;omega
  rw [actual_spherical_root_kernel_coefficient p E F hs hr y R hR j hj f]
  dsimp only [C,L]
  ring

end WP.V5.Stage1.SphereLimit
