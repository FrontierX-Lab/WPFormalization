import Papers.WP.Proof.Local.SphereActualCapCoefficients.Antidiag

/-! The SAME actual spherical root functional and cap WP factors have
the original signed coefficient normalization, with physical Jacobian. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped Classical BigOperators
namespace WP.V5.Stage1.SphereCoefficient
open WP.External WP.V5.Local WP.V5.Stage1.SphereAllocation
open WP.V5.RootFunctional WP.V5.Stage1.BoundaryGraph WP.Task2.CoefficientsWindows
open WP.V5.ExteriorSource WP.V5.SourceSlotRealization WP.V5.GenuineChildCut WP.V5.RawFibre

theorem actual_cap_vector_sum_labelled {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (k n a : ℕ) (ha : a≤n) (L : Fin k→ℝ) (I : ℝ) :
    let _ : Fintype (CapCuspVectors k n a) := Fintype.ofFinite _
    (∑m : CapCuspVectors k n a,
      I*(n.factorial:ℝ)*
        (∏i,wpVolume G 0 (m.val i+1) (extendBoundaryLengths (m.val i+1) (fun _ : Fin 1 => L i)))/
        ((a.factorial:ℝ)*(∏i,((m.val i).factorial:ℝ))*cuspVolume G 0 n))=
      labelledFunctionalAllocation P G 0 n a (fun _ : Fin k => 0) (fun _ => 1)
        (fun i _ => L i) I := by
  let _ : Fintype (CapCuspVectors k n a) := Fintype.ofFinite _
  dsimp only
  let f (m : StableCapAntidiag k n a) : ℝ :=
    labelledFunctionalTerm P G 0 n a (fun _ : Fin k => 0) (fun _ => 1) m.val (fun i _ => L i) I
  have hs : labelledFunctionalAllocation P G 0 n a (fun _ : Fin k => 0) (fun _ => 1)
      (fun i _ => L i) I=∑m : StableCapAntidiag k n a,f m := by
    dsimp only [labelledFunctionalAllocation]
    rw [←Finset.sum_filter]
    exact (Finset.sum_coe_sort _ _).symm
  rw [hs]
  have hm (m : CapCuspVectors k n a) :
      I*(n.factorial:ℝ)*
        (∏i,wpVolume G 0 (m.val i+1) (extendBoundaryLengths (m.val i+1) (fun _ : Fin 1 => L i)))/
        ((a.factorial:ℝ)*(∏i,((m.val i).factorial:ℝ))*cuspVolume G 0 n)=
      f (capVectorAntidiagEquiv k n a ha m) := by
    change _=I*(n.factorial:ℝ)*
      (∏i,wpVolume G 0 (1+m.val i) (extendBoundaryLengths (1+m.val i) (fun _ : Fin 1 => L i)))/
      ((a.factorial:ℝ)*(∏i,((m.val i).factorial:ℝ))*cuspVolume G 0 n)
    congr 2
    apply Finset.prod_congr rfl
    intro i _hi
    exact congrArg (fun d => wpVolume G 0 d (extendBoundaryLengths d (fun _ : Fin 1 => L i)))
      (Nat.add_comm (m.val i) 1)
  calc
    _=∑m : CapCuspVectors k n a,f (capVectorAntidiagEquiv k n a ha m) :=
      Finset.sum_congr rfl fun m _ => hm m
    _=_ := (capVectorAntidiagEquiv k n a ha).sum_comp f

theorem actual_cap_vector_coefficient {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (k n a : ℕ) (hn : 1≤n) (hParent : WP.Stable 0 n) (ha : a≤n)
    (hRoot : WP.Stable 0 (a+k)) (L : Fin k→ℝ) (I : ℝ) :
    let _ : Fintype (CapCuspVectors k n a) := Fintype.ofFinite _
    (∑m : CapCuspVectors k n a,
      I*(n.factorial:ℝ)*
        (∏i,wpVolume G 0 (m.val i+1) (extendBoundaryLengths (m.val i+1) (fun _ : Fin 1 => L i)))/
        ((a.factorial:ℝ)*(∏i,((m.val i).factorial:ℝ))*cuspVolume G 0 n))=
      ((n:ℝ)*(2*Real.pi^2)^(-(k:ℤ))/(a.factorial:ℝ))*normalizedFunctional 0 a k I*
        (PowerSeries.coeff (n-a) (∏i,boundarySeries P G 0 1 (fun _ : Fin 1 => L i))/
          realCoeff (iteratedDeriv 1 (Phi P 0)) (n-1)) := by
  let _ : Fintype (CapCuspVectors k n a) := Fintype.ofFinite _
  dsimp only
  rw [actual_cap_vector_sum_labelled G k n a ha L I]
  simpa only [Nat.cast_zero,zero_sub] using
    actual_signed_cusp_convolution P G 0 n 0 a k 0 k
      (fun _ => 0) (fun _ => 1) (fun i _ => L i) I hn hParent ha hRoot
      (by simp) (by simp)

/-- The SAME original actual root-I_f density, not an arbitrary numerator.
All physical lengths, the one Jacobian and original parent volume are
retained by the preceding full allocation equivalence. -/
theorem actual_spherical_root_kernel_coefficient {P : WP.PsiTheory}
    {G : WeilPeterssonGeometry.{u,v} P} {k n a : ℕ}
    (p : SlotPattern k) (E0 : ExteriorAllocation p 0 n 0 a)
    (F : FibreFamily G) (hParent : WP.Stable 0 n) (hr : WP.Stable 0 (a+k))
    (x : PositiveLengths (Fintype.card p.Edge))
    (R : ℝ) (hR : 0≤R) (j : ℕ) (hj : 0<j) (f : BorelWindowTest R j) :
    literalExteriorKernel (n:=n) p F 0 0 a hr x R hR j hj f=
      (∏e,x.val e)*((n:ℝ)*(2*Real.pi^2)^(-(k:ℤ))/(a.factorial:ℝ))*
        normalizedFunctional 0 a k (rootIntegralAt p F 0 a hr x R hR j hj f)*
        (PowerSeries.coeff (n-a)
          (∏i : Fin k,boundarySeries P G 0 1
            (fun _ : Fin 1 => p.slotLengths (fun e => x.val (edgeLab p e)) i))/
          realCoeff (iteratedDeriv 1 (Phi P 0)) (n-1)) := by
  let _ : Finite (ExteriorAllocation p 0 n 0 a) := finiteExteriorAllocation p 0 n 0 a hr
  let _ : Fintype (ExteriorAllocation p 0 n 0 a) := Fintype.ofFinite _
  let _ : Fintype (CapCuspVectors k n a) := Fintype.ofFinite _
  let I := rootIntegralAt p F 0 a hr x R hR j hj f
  let L : Fin k→ℝ := p.slotLengths (fun e => x.val (edgeLab p e))
  have ha : a≤n := by have h := E0.property.1;omega
  have hn : 1≤n := by change 2<2*0+n at hParent;omega
  have hcoef := actual_cap_vector_coefficient G k n a hn hParent ha hr L I
  dsimp only at hcoef
  dsimp only [literalExteriorKernel]
  rw [←Finset.sum_div,actual_exterior_sum_cap_vectors p E0 G hr x]
  have hsum :
      I*(∏e,x.val e)*
        ((∑m : CapCuspVectors k n a,
          (n.factorial:ℝ)/(a.factorial*(∏i,((m.val i).factorial:ℝ)))*
            ∏i,wpVolume G 0 (m.val i+1)
              (extendBoundaryLengths (m.val i+1) (fun _ : Fin 1 => L i)))/cuspVolume G 0 n)=
      (∏e,x.val e)*
        (∑m : CapCuspVectors k n a,
          I*(n.factorial:ℝ)*
            (∏i,wpVolume G 0 (m.val i+1)
              (extendBoundaryLengths (m.val i+1) (fun _ : Fin 1 => L i)))/
            ((a.factorial:ℝ)*(∏i,((m.val i).factorial:ℝ))*cuspVolume G 0 n)) := by
    rw [Finset.sum_div,Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _hm
    ring
  change I*(∏e,x.val e)*
    ((∑m : CapCuspVectors k n a,
      (n.factorial:ℝ)/(a.factorial*(∏i,((m.val i).factorial:ℝ)))*
        ∏i,wpVolume G 0 (m.val i+1)
          (extendBoundaryLengths (m.val i+1) (fun _ : Fin 1 => L i)))/cuspVolume G 0 n)=_
  rw [hsum,hcoef]
  ring

end WP.V5.Stage1.SphereCoefficient
