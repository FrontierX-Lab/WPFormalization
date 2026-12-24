import Papers.WP.Proof.Coefficients.V5FixedGenusClassified.Weight
import Papers.WP.Proof.Coefficients.V5ActualBoundaryGraph.CapValue

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
universe u v
open Filter Set
open scoped Topology BigOperators
namespace WP.V5.FixedGenusProfiles
open WP WP.External WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.ActualBoundaryGraph
open WP.V5.Stage1.StableGenusGamma WP.V5.FixedGenusClassified
open WP.V5.Stage1.ClassifiedWeight WP.V5.Stage1.ClassifiedCoefficient
open WP.V5.Stage1.GraphCoefficient WP.V5.Stage1.GraphLabels WP.V5.Stage1.CarrierBox

lemma classified_zero_stable_exact (P:PsiTheory)(G:WeilPeterssonGeometry.{u,v} P)
 (b N:ℕ)(q:Fin b→ℕ)(p:Fin 0→ℕ)(Lc:∀i,Fin (q i)→ℝ)(Ls:∀i,Fin (p i)→ℝ):
 classifiedGraphSeries P G b 0 N q p Lc Ls=
  if N=0 then capProductSeries P G b q Lc else 0:=by
 unfold classifiedGraphSeries
 rw [stable_boundary_series_literal]
 by_cases hN:N=0
 · subst N
   simp [stableGenusAllocations]
 · simp [stableGenusAllocations,hN,Ne.symm hN]

/-- Actual w=0 numerator: impossible total genus is exactly zero, otherwise
ALL unstable factors have the genuine uniform critical -3/2 envelope. -/
theorem actual_zero_stable_critical_bound (P:PsiTheory)
 (G:WeilPeterssonGeometry.{u,v} P)(b N:ℕ)(q:Fin b→ℕ)(p:Fin 0→ℕ)
 (hq:∀i,1≤q i)(hq2:∀i,q i≤2)(L0:ℝ)(hL0:0≤L0):
 ∃C:ℝ,0<C ∧∀(Lc:∀i,Fin (q i)→ℝ)(Ls:∀i,Fin (p i)→ℝ),
  (∀i j,Lc i j∈Icc (0:ℝ) L0)→∀n:ℕ,
  0≤PowerSeries.coeff n (classifiedGraphSeries P G b 0 N q p Lc Ls)*xCritical^n ∧
  PowerSeries.coeff n (classifiedGraphSeries P G b 0 N q p Lc Ls)*xCritical^n≤
    C*Real.rpow ((n:ℝ)+1) (-3/2):=by
 obtain ⟨C,hC,hCap⟩:=cap_product_real_majorant P G b q hq hq2 L0 hL0
 refine ⟨C,hC,?_⟩
 intro Lc Ls hLc n
 rw [classified_zero_stable_exact]
 split_ifs
 · simpa only [WP.V5.Stage1.CapProductTails.powerTail,Real.rpow_eq_pow] using
    hCap Lc hLc xCritical ⟨Analysis.xCritical_pos_parameter.le,le_rfl⟩ n
 · simp only [map_zero,zero_mul]
   exact ⟨le_rfl,mul_nonneg hC.le (Real.rpow_nonneg (by positivity) _)⟩

/-- The completely unstable ACTUAL labelled graph weight has the original
O(n^(1/2-alpha(g,1))) bound, uniformly in all physical lengths. In every
fixed positive genus this is O(n^-1/2) or better, without a genus threshold. -/
theorem actual_all_unstable_weight_fixed_genus (P:PsiTheory)
 (G:WeilPeterssonGeometry.{u,v} P)(g h0 k sigma u0 v0 c:ℕ)
 (p:Fin 0→ℕ)(h ac kc:Fin c→ℕ)
 (hgenus:(∑i,h i)=h0)(hCarrierSlots:(∑i,kc i)=k)
 (hCarrier:∀i,Stable (h i) (ac i+kc i))
 (hslots:(∑i,p i)+u0+2*v0+2*sigma=k)
 (hconnected:u0+v0+0+c≤k-sigma+1)
 (hg:fixedGraphGenusDeficit h0 k sigma (u0+v0+0) c≤g)(L0:ℝ)(hL0:0≤L0):
 ∃K:ℝ,0<K ∧∀ᶠn:ℕ in atTop,
  ∀(Lc:∀i,Fin (capDegrees u0 v0 i)→ℝ)(Ls:∀i,Fin (p i)→ℝ)(R:∀i,Fin (kc i)→ℝ),
  (∀i j,Lc i j∈Icc (0:ℝ) L0)→(∀i j,R i j∈Icc (0:ℝ) L0)→
  0≤classifiedLabeledWeight P G h0 k sigma u0 v0 0 c p h ac kc g n Lc Ls R ∧
  classifiedLabeledWeight P G h0 k sigma u0 v0 0 c p h ac kc g n Lc Ls R≤
   K*Real.rpow ((n:ℝ)+1) (-(5*(g:ℝ)-5)/2-1/2):=by
 let d:=fixedGraphGenusDeficit h0 k sigma (u0+v0+0) c
 obtain ⟨D,hD,hBound⟩:=actual_zero_stable_critical_bound P G (u0+v0) (g-d) (capDegrees u0 v0) p
  (capDegrees_positive u0 v0) (capDegrees_le_two u0 v0) L0 hL0
 let S:Set ((∀i,Fin (capDegrees u0 v0 i)→ℝ)×(∀i,Fin (p i)→ℝ)):=
  {x|∀i j,x.1 i j∈Icc (0:ℝ) L0}
 let F:=fun x:(∀i,Fin (capDegrees u0 v0 i)→ℝ)×(∀i,Fin (p i)→ℝ)=>
  classifiedGraphSeries P G (u0+v0) 0 (g-d) (capDegrees u0 v0) p x.1 x.2
 obtain ⟨C,hC,hParent⟩:=critical_power_actual_parent_bound P G g (∑i,ac i) 1 le_rfl S F (-3/2) D hD
  (fun x hx n=>hBound x.1 x.2 hx n)
 obtain ⟨V,hV,hVolume⟩:=normalized_carrier_box_uniform P G h ac kc hCarrier L0 hL0
 let Q:ℝ:=(2*Real.pi^2)^((sigma:ℤ)-(k:ℤ))/(∏i,((ac i).factorial:ℝ))
 have hQ:0<Q:=by dsimp only [Q];positivity
 refine ⟨Q*V*C,mul_pos (mul_pos hQ hV) hC,?_⟩
 filter_upwards [hParent,eventually_ge_atTop (max (∑i,ac i) 3)] with n hn hLarge
 intro Lc Ls R hLc hR
 have hn1:1≤n:=by have:3≤n:=(le_max_right _ _).trans hLarge;omega
 have hnPos:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
 have hPar:Stable g n:=by have:3≤n:=(le_max_right _ _).trans hLarge;unfold Stable;omega
 have ha0:(∑i,ac i)≤n:=(le_max_left _ _).trans hLarge
 have hh:=hn (Lc,Ls) hLc
 have hRatio:0≤PowerSeries.coeff (n-∑i,ac i) (F (Lc,Ls))/
   realCoeff (iteratedDeriv 1 (Phi P g)) (n-1) ∧
   PowerSeries.coeff (n-∑i,ac i) (F (Lc,Ls))/
   realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)≤
    C*Real.rpow ((n:ℝ)+1) (-3/2-(5*(g:ℝ)-5)/2):=by
  have he:(n:ℝ)*PowerSeries.coeff (n-∑i,ac i) (F (Lc,Ls))/
     realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)/(n:ℝ)^1=
    PowerSeries.coeff (n-∑i,ac i) (F (Lc,Ls))/realCoeff (iteratedDeriv 1 (Phi P g)) (n-1):=by
   rw [pow_one]
   field_simp
  simpa only [he,Nat.sub_self,Nat.cast_zero,sub_zero] using hh
 have hCar:=hVolume R hR
 rw [classified_labeled_weight_coefficient P G h0 k sigma u0 v0 0 c p h ac kc
   hgenus hCarrierSlots hslots hconnected g n hn1 hPar ha0 hCarrier hg Lc Ls R]
 have hEq:(n:ℝ)*(2*Real.pi^2)^((sigma:ℤ)-(k:ℤ))/(∏i,((ac i).factorial:ℝ))=(n:ℝ)*Q:=by
  dsimp only [Q];ring
 rw [hEq]
 refine ⟨mul_nonneg (mul_nonneg (mul_nonneg hnPos.le hQ.le) hCar.1) hRatio.1,?_⟩
 calc
  _≤((n:ℝ)+1)*Q*V*(C*Real.rpow ((n:ℝ)+1) (-3/2-(5*(g:ℝ)-5)/2)):=
   mul_le_mul
    (mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hQ.le)
      hCar.2 hCar.1 (by positivity)) hRatio.2 hRatio.1 (by positivity)
  _=(Q*V*C)*Real.rpow ((n:ℝ)+1) (-(5*(g:ℝ)-5)/2-1/2):=by
   have hbase:0<(n:ℝ)+1:=by positivity
   have he:-(5*(g:ℝ)-5)/2-1/2=1+(-3/2-(5*(g:ℝ)-5)/2):=by ring
   rw [he]
   simp only [Real.rpow_eq_pow]
   rw [Real.rpow_add hbase,Real.rpow_one]
   ring

end WP.V5.FixedGenusProfiles
