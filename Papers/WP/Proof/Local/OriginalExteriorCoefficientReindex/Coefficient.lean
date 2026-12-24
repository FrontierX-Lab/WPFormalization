import Papers.WP.Proof.Local.OriginalExteriorCoefficientReindex.Sum

/-! Original W.7 Block-p allocation sum, rather than an arbitrary genus
family, is exactly its actual boundary-series coefficient. No analytic or
asymptotic result is an extra hypothesis. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
universe u v
open scoped Classical BigOperators UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.ExteriorSeries
open WP.External WP.V5.Local WP.V5.Local.TupleIntegral WP.V5.ExteriorSource WP.V5.SourceSlotRealization
open WP.V5.GenuineChildCut WP.V5.RawFibre WP.V5.RootFunctional WP.V5.Stage1.BoundaryGraph
open WP.Task2.CoefficientsWindows
variable {k n:ℕ}(p:SlotPattern k){P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}

/-- Exact complete source density, including the ACTUAL Block-p genus
family and original cusp antidiagonal, with the signed root I_f retained. -/
theorem original_density_coefficient (F:FibreFamily G)(g h0 a:ℕ)
 (hParent:Stable g n)(hr:Stable h0 (a+k))(hn:1≤n)(ha:a≤n)
 (y:PositiveLengths (Fintype.card p.Edge))(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j):
 let _ : Finite (ExteriorAllocation p g n h0 a):=finiteExteriorAllocation p g n h0 a hr
 let _ : Fintype (ExteriorAllocation p g n h0 a):=Fintype.ofFinite _
 (∑E:ExteriorAllocation p g n h0 a,
   rootIntegralAt p F h0 a hr y R hR j hj f*exteriorWeight (G:=G) p g h0 a E y/cuspVolume G g n)=
 ((n:ℝ)*(2*Real.pi^2)^((p.selfPairs:ℤ)-(k:ℤ))/(a.factorial:ℝ))*
   normalizedFunctional h0 a k (rootIntegralAt p F h0 a hr y R hR j hj f)*
   (PowerSeries.coeff (n-a)
     (allocatedBoundarySeries P G (degree p) (physicalLengths p y) (genusFamily p g h0))/
     realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)):=by
 dsimp only
 rw [original_sum_eq_genus_sum p F g h0 a hr ha]
 exact actual_signed_genus_coefficient P G g n h0 a k p.selfPairs (Fintype.card (Block p))
   (genusFamily p g h0) (degree p) (physicalLengths p y) _ hn hParent ha hr
   (fun gen hgen=>(mem_genusFamily_iff p g h0 gen).mp hgen) (degree_sum p)

/-- The printed positive-length kernel is the actual coefficient density
with ONE physical Jacobian. No parent volume or cusp factor is duplicated. -/
theorem literal_kernel_coefficient (F:FibreFamily G)(g h0 a:ℕ)
 (hParent:Stable g n)(hr:Stable h0 (a+k))(hn:1≤n)(ha:a≤n)
 (y:PositiveLengths (Fintype.card p.Edge))(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j):
 literalExteriorKernel (n:=n) p F g h0 a hr y R hR j hj f=
 (∏e,y.val e)*
   (((n:ℝ)*(2*Real.pi^2)^((p.selfPairs:ℤ)-(k:ℤ))/(a.factorial:ℝ))*
     normalizedFunctional h0 a k (rootIntegralAt p F h0 a hr y R hR j hj f)*
     (PowerSeries.coeff (n-a)
       (allocatedBoundarySeries P G (degree p) (physicalLengths p y) (genusFamily p g h0))/
       realCoeff (iteratedDeriv 1 (Phi P g)) (n-1))):=by
 let _ : Finite (ExteriorAllocation p g n h0 a):=finiteExteriorAllocation p g n h0 a hr
 let _ : Fintype (ExteriorAllocation p g n h0 a):=Fintype.ofFinite _
 have he:=original_density_coefficient p F g h0 a hParent hr hn ha y R hR j hj f
 rw [←he]
 unfold literalExteriorKernel
 rw [Finset.mul_sum,Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro E _
 ring

/-- The n<a branch is genuinely empty from the ORIGINAL source cusp
conservation. Truncated coefficient extraction is never used there. -/
theorem literal_kernel_zero_of_cusps_lt (F:FibreFamily G)(g h0 a:ℕ)
 (hr:Stable h0 (a+k))(ha:n<a)
 (y:PositiveLengths (Fintype.card p.Edge))(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j):
 literalExteriorKernel (n:=n) p F g h0 a hr y R hR j hj f=0:=by
 let _ : Finite (ExteriorAllocation p g n h0 a):=finiteExteriorAllocation p g n h0 a hr
 let _ : Fintype (ExteriorAllocation p g n h0 a):=Fintype.ofFinite _
 unfold literalExteriorKernel
 dsimp only
 apply mul_eq_zero_of_right
 apply Finset.sum_eq_zero
 intro E _
 exact (no_allocation_of_cusps_lt p g n h0 a ha E).elim

end WP.V5.ExteriorSeries
