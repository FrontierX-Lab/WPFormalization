import Papers.WP.Proof.Coefficients.V5FixedGenusConvolution.Mixed
import Papers.WP.Proof.Coefficients.V5ActualBoundaryGraph.GraphSeries

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
universe u v
open scoped BigOperators
namespace WP.V5.FixedGenusClassified
open WP WP.External WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.ActualBoundaryGraph
open WP.V5.Stage1.StableGenusGamma WP.V5.FixedGenusConvolution

lemma stable_allocation_power_identity (w N:ℕ)(p:Fin w→ℕ)
 (a:Fin w→Fin (N+1))(ha:a∈stableGenusAllocations w N p):
 (∑i:Fin w,((5*(a i:ℝ)-5)/2+(p i:ℝ)))=
  (5*(N:ℝ)-5*w)/2+∑i:Fin w,(p i:ℝ):=by
 have hsum:(∑i:Fin w,(a i:ℝ))=(N:ℝ):=by
  exact_mod_cast ((mem_stableGenusAllocations w N p a).mp ha).1
 calc
  _=(∑i:Fin w,((5/2:ℝ)*(a i:ℝ)-5/2+(p i:ℝ))):=by
   apply Finset.sum_congr rfl
   intro i _
   ring
  _=(5/2:ℝ)*(∑i:Fin w,(a i:ℝ))-(5/2:ℝ)*(w:ℝ)+∑i:Fin w,(p i:ℝ):=by
   simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
   ring
  _=_:=by rw [hsum];ring


/-- The actual complete stable-genus allocation sum has the SAME critical
power as each allocation. Every allocation is retained; the constant is
uniform in all physical lengths and all coefficient indices. -/
theorem actual_classified_critical_bound (P:PsiTheory)
 (G:WeilPeterssonGeometry.{u,v} P)(b w N:ℕ)(hw:0<w)(q:Fin b→ℕ)(p:Fin w→ℕ)
 (hq:∀i,1≤q i)(hq2:∀i,q i≤2)(hp:∀i,1≤p i)(L0:ℝ)(hL0:0≤L0):
 ∃C:ℝ,0<C ∧∀(Lc:∀i,Fin (q i)→ℝ)(Ls:∀i,Fin (p i)→ℝ),
  (∀i j,Lc i j∈Set.Icc (0:ℝ) L0)→(∀i j,Ls i j∈Set.Icc (0:ℝ) L0)→∀n:ℕ,
  0≤PowerSeries.coeff n (classifiedGraphSeries P G b w N q p Lc Ls)*xCritical^n ∧
  PowerSeries.coeff n (classifiedGraphSeries P G b w N q p Lc Ls)*xCritical^n≤
   C*Real.rpow ((n:ℝ)+1) ((5*(N:ℝ)-5*w)/2+(∑i:Fin w,(p i:ℝ))-1):=by
 classical
 let I:Type:={a:Fin w→Fin (N+1) //a∈stableGenusAllocations w N p}
 have family(a:I):=actual_mixed_boundary_product_critical_bound P G hw
  (fun i=>(a.val i:ℕ)) p ((mem_stableGenusAllocations w N p a.val).mp a.property).2 hp q hq hq2 L0 hL0
 choose Ca hCa hB using family
 let C:ℝ:=1+∑a:I,Ca a
 have hCsum:0≤∑a:I,Ca a:=Finset.sum_nonneg (fun a _=>(hCa a).le)
 have hC:0<C:=by dsimp [C];linarith
 refine ⟨C,hC,?_⟩
 intro Lc Ls hLc hLs n
 have hExpand:classifiedGraphSeries P G b w N q p Lc Ls=
   ∑a:I,(capProductSeries P G b q Lc)*(∏i,boundarySeries P G (a.val i) (p i) (Ls i)):=by
  unfold classifiedGraphSeries
  rw [stable_boundary_series_literal,Finset.mul_sum]
  exact (Finset.sum_coe_sort (stableGenusAllocations w N p)
   (fun a=>capProductSeries P G b q Lc*(∏i,boundarySeries P G (a i) (p i) (Ls i)))).symm
 have hTerm(a:I):0≤PowerSeries.coeff n
   (capProductSeries P G b q Lc*(∏i,boundarySeries P G (a.val i) (p i) (Ls i)))*xCritical^n ∧
   PowerSeries.coeff n
    (capProductSeries P G b q Lc*(∏i,boundarySeries P G (a.val i) (p i) (Ls i)))*xCritical^n≤
   Ca a*Real.rpow ((n:ℝ)+1) ((5*(N:ℝ)-5*w)/2+(∑i:Fin w,(p i:ℝ))-1):=by
  have hh:=hB a Ls Lc hLs hLc n
  rw [stable_allocation_power_identity w N p a.val a.property] at hh
  simpa only [capProductSeries,mul_comm] using hh
 rw [hExpand,map_sum,Finset.sum_mul]
 refine ⟨Finset.sum_nonneg (fun a _=>(hTerm a).1),?_⟩
 calc
  _≤∑a:I,Ca a*Real.rpow ((n:ℝ)+1) ((5*(N:ℝ)-5*w)/2+(∑i:Fin w,(p i:ℝ))-1):=
   Finset.sum_le_sum (fun a _=>(hTerm a).2)
  _=(∑a:I,Ca a)*Real.rpow ((n:ℝ)+1) ((5*(N:ℝ)-5*w)/2+(∑i:Fin w,(p i:ℝ))-1):=by
   rw [Finset.sum_mul]
  _≤C*Real.rpow ((n:ℝ)+1) ((5*(N:ℝ)-5*w)/2+(∑i:Fin w,(p i:ℝ))-1):=
   mul_le_mul_of_nonneg_right (by dsimp [C];linarith) (Real.rpow_nonneg (by positivity) _)

end WP.V5.FixedGenusClassified
