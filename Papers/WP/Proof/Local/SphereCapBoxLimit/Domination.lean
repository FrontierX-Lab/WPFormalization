import Papers.WP.Proof.Local.SphereCapBoxLimit.Profile
import Papers.WP.Proof.Local.ActualRootLengthBox.Integrable

/-! Honest uniform physical-box domination of the actual spherical
source density. Constants precede ALL physical vectors and bounded tests. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
universe u v w
open Set Filter MeasureTheory
open scoped Topology BigOperators Classical ENNReal UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.SphereLimit
open WP.External WP.Task2.CoefficientsWindows
open WP.V5.Stage1.SphereCap WP.V5.Stage1.BoundaryGraph
open WP.V5.Local WP.V5.ExteriorSource WP.V5.RootFunctional WP.V5.GenuineChildCut
open WP.V5.SourceSlotRealization WP.V5.Stage1.SphereCoefficient WP.V5.Spectral

theorem actual_shifted_product_box_bound (P : WP.PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) (k a : ℕ) (W : ℝ) (hW : 0≤W) :
    ∃C : ℝ,0<C ∧ ∃N : ℕ,∀n : ℕ,N≤n → ∀L : Fin k→ℝ,
      (∀i,L i∈Icc (0:ℝ) W) →
      |PowerSeries.coeff (n-a) (∏i : Fin k,boundarySeries P G 0 1 (fun _ => L i))/
        realCoeff (iteratedDeriv 1 (Phi P 0)) (n-1)|≤C := by
  obtain ⟨C,hC,N,hN⟩ := actual_unstable_product_box_bound P G 1 (by omega) (by omega)
    k (fun _ => 1) (fun _ => by omega) (fun _ => by omega) W hW
  let D := |WP.xCritical^((a:ℤ)-1)|+1
  have hD : 0<D := by dsimp [D];positivity
  have hs := actual_sphere_parent_shift P G a
  have he := (hs.abs.eventually_lt_const (lt_add_one _)).and
    (hs.eventually_const_lt (zpow_pos WP.Analysis.xCritical_pos_parameter _))
  obtain ⟨Ns,hNs⟩ := eventually_atTop.mp he
  refine ⟨C*D,mul_pos hC hD,max Ns (N+a),?_⟩
  intro n hn L hL
  have hshift := hNs n (by omega)
  have hden : realCoeff (iteratedDeriv 1 (Phi P 0)) (n-a)≠0 := by
    intro hz
    rw [hz,zero_div] at hshift
    exact (lt_irrefl 0 hshift.2)
  have hcap := hN (n-a) (by omega) (fun i _ => L i) (fun i _ => hL i)
  have hEq : PowerSeries.coeff (n-a) (∏i : Fin k,boundarySeries P G 0 1 (fun _ => L i))/
      realCoeff (iteratedDeriv 1 (Phi P 0)) (n-1)=
      (PowerSeries.coeff (n-a) (∏i : Fin k,boundarySeries P G 0 1 (fun _ => L i))/
        realCoeff (iteratedDeriv 1 (Phi P 0)) (n-a))*
      (realCoeff (iteratedDeriv 1 (Phi P 0)) (n-a)/
        realCoeff (iteratedDeriv 1 (Phi P 0)) (n-1)) := by field_simp [hden]
  rw [hEq,abs_mul]
  exact mul_le_mul hcap hshift.1.le (abs_nonneg _) hC.le

open WP.External.HyperbolicPacking
open WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.TupleIntegral
open WP.V5.RawFibre WP.V5.Stage1.RootLengthBox WP.V5.CutEdgeReindex WP.V5.NativeRootBudget
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W0 : ClassicalWPSource SB) (S : ClassicalBorderedSlices W0) (F : FibreFamily G)
  (hF : ∀(a b : ℕ)(st : WP.Stable a b)(L : Fin b→ℝ)(hL : ∀i,0≤L i)
    (R0 : ℝ)(hR0 : 0≤R0)(j0 : ℕ)(hj0 : 0<j0)(f : BorelWindowTest R0 j0)
    (rho : MarkedRepresentation (W0.typeData a b st).referencePeripheral L),
    F a b st L hL R0 hR0 j0 hj0 f
      ((S.typeSource a b st).toOriginal L hL (toModuli rho))=
      WP.V5.ActualSignedFibre.signedFibre
        (WP.V5.ActualCutFibres.representedCoreGroup (W0.typeData a b st).referencePeripheral L rho)
        R0 j0 (extendWindowTest f.val))

include hF in
/-- The SAME actual source kernel, with its true ambient sphere area,
has one linear envelope BEFORE all tests and physical edge vectors. -/
theorem actual_spherical_profile_uniform_box_bound {k n0 a : ℕ}
    (p : SlotPattern k) (E0 : ExteriorAllocation p 0 n0 0 a)
    (hr : WP.Stable 0 (a+k)) (R : ℝ) (hR : 0≤R) (j : ℕ) (hj : 0<j)
    (hBudget : a+k≤rootCap R j+2) :
    ∃B : ℝ,0≤B ∧ ∃N : ℕ,∀n : ℕ,N≤n →
      ∀(f : BorelWindowTest R j)(C : ℝ),0≤C → (∀t,|f.val t|≤C) →
      ∀y : PositiveLengths (Fintype.card p.Edge),
        y∈physicalBox (Fintype.card p.Edge) (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)) →
        |literalExteriorKernel (n:=n) p F 0 0 a hr y R hR j hj f/
          (2*Real.pi*((n:ℝ)-2))|≤B*C := by
  let W := 4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)
  have hW : 0≤W := by dsimp [W];positivity
  obtain ⟨BI,hBI,hIBound⟩ := actual_root_jacobian_uniform_box_bound W0 S F hF R hR j hj
  obtain ⟨BC,hBC,NC,hCBound⟩ := actual_shifted_product_box_bound P G k a W hW
  let D := |1/(2*Real.pi)|+1
  have hD : 0<D := by dsimp [D];positivity
  obtain ⟨NA,hNA⟩ := eventually_atTop.mp
    (ambient_sphere_scale_tendsto.abs.eventually_lt_const (lt_add_one _))
  let C0 := (2*Real.pi^2)^(-(k:ℤ))/(a.factorial:ℝ)
  have hC0 : 0≤C0 := by dsimp [C0];positivity
  refine ⟨D*C0*BI*BC,by positivity,max 3 (max (a+2*k) (max NA NC)),?_⟩
  intro n hn f C hC hfC y hy
  let L : Fin k→ℝ := p.slotLengths (fun e => y.val (edgeLab p e))
  have hL(i : Fin k) : L i∈Icc (0:ℝ) W := by
    dsimp only [L]
    rw [source_slot_length p (fun _ => 0) (fun t : Fin 0 => Fin.elim0 t)]
    exact ⟨(y.property _).le,hy _⟩
  have hbI := hIBound 0 a k hr p (by omega) f C hC hfC y hy
  have hbC := hCBound n (by omega) L hL
  have hbA := (hNA n (by omega)).le
  obtain ⟨E⟩ := exists_spherical_allocation_of_large_cusps p E0 n (by omega)
  have hs : WP.Stable 0 n := by change 2<2*0+n;omega
  rw [actual_spherical_root_kernel_coefficient p E F hs hr y R hR j hj f]
  have hEq : (∏e,y.val e)*((n:ℝ)*(2*Real.pi^2)^(-(k:ℤ))/(a.factorial:ℝ))*
      normalizedFunctional 0 a k (rootIntegralAt p F 0 a hr y R hR j hj f)*
      (PowerSeries.coeff (n-a) (∏i : Fin k,boundarySeries P G 0 1 (fun _ => L i))/
        realCoeff (iteratedDeriv 1 (Phi P 0)) (n-1))/(2*Real.pi*((n:ℝ)-2))=
      ((n:ℝ)/(2*Real.pi*((n:ℝ)-2)))*C0*
        (normalizedFunctional 0 a k (rootIntegralAt p F 0 a hr y R hR j hj f)*(∏e,y.val e))*
      (PowerSeries.coeff (n-a) (∏i : Fin k,boundarySeries P G 0 1 (fun _ => L i))/
        realCoeff (iteratedDeriv 1 (Phi P 0)) (n-1)) := by dsimp only [C0];ring
  change |(∏e,y.val e)*((n:ℝ)*(2*Real.pi^2)^(-(k:ℤ))/(a.factorial:ℝ))*
      normalizedFunctional 0 a k (rootIntegralAt p F 0 a hr y R hR j hj f)*
      (PowerSeries.coeff (n-a) (∏i : Fin k,boundarySeries P G 0 1 (fun _ => L i))/
        realCoeff (iteratedDeriv 1 (Phi P 0)) (n-1))/(2*Real.pi*((n:ℝ)-2))|≤_
  rw [hEq,abs_mul,abs_mul,abs_mul,abs_of_nonneg hC0]
  have hu := mul_le_mul
    (mul_le_mul (mul_le_mul_of_nonneg_right hbA hC0) hbI (abs_nonneg _) (mul_nonneg hD.le hC0))
    hbC (abs_nonneg _) (mul_nonneg (mul_nonneg hD.le hC0) (mul_nonneg hBI hC))
  exact hu.trans_eq (by ring)

end WP.V5.Stage1.SphereLimit
