import Papers.WP.Proof.Coefficients.V5FixedGenusProfiles.NoStable
import Papers.WP.Proof.Combinatorics.ProfilePower.Profile

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
open scoped BigOperators Classical Topology
universe u v
namespace WP.V5.FixedZeroProfile
open Set Filter WP WP.External WP.RandomGeometry WP.Critical
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.RootedProfile WP.V5.Stage1.CarrierCut
open WP.V5.Stage1.GraphCoefficient WP.V5.Stage1.ActualBoundaryGraph WP.V5.Stage1.BoundaryGraph
open WP.V5.Stage1.ProfilePower WP.V5.FixedGenusClassified WP.V5.FixedGenusProfiles

/-- Uniform fixed-genus bound for the ORIGINAL physical profile with no
stable exterior component. Its negative critical coefficient power is
retained; no large-genus or saddle hypothesis is used. -/
theorem actual_zero_stable_physical_profile_bound
 (P:PsiTheory)(G:WeilPeterssonGeometry.{u,v} P)
 {r q u0 v0:ℕ}(S:CutSkeleton r q)(hS:S.Connected)(U:Finset (Fin q))
 (e:Fin (Finset.univ\U).card≃Fin (u0+v0+0))
 (hCaps:capDegreesOf S U e=capDegrees u0 v0)(hc:U.card=1∨U.card=2)
 (h d:Fin q→ℕ)(hRoot:∀i∈U,Stable (h i) (S.degree i+d i))
 (g:ℕ)(L0:ℝ)(hL0:0≤L0):
 ∃C:ℝ,0<C ∧∀ᶠn:ℕ in atTop,∀x:Fin r→ℝ,(∀f,x f∈Icc (0:ℝ) L0)→
  0≤(profileKernel P G S U h d g n
    (actualProfileAllocations S U e (g-genusDeficit r q U h)) x/cuspVolume G g n)/(n:ℝ)^U.card ∧
  (profileKernel P G S U h d g n
    (actualProfileAllocations S U e (g-genusDeficit r q U h)) x/cuspVolume G g n)/(n:ℝ)^U.card≤
   C*Real.rpow ((n:ℝ)+1) (-3/2-(5*(g:ℝ)-5)/2-(U.card-1:ℕ)):=by
 have hc1:1≤U.card:=by rcases hc with hh|hh <;> omega
 have hq:∀i,1≤capDegreesOf S U e i:=by
  intro i
  rw [hCaps]
  exact capDegrees_positive u0 v0 i
 have hq2:∀i,capDegreesOf S U e i≤2:=by
  intro i
  rw [hCaps]
  exact capDegrees_le_two u0 v0 i
 let deficit:=genusDeficit r q U h
 obtain ⟨D,hD,hCoeff⟩:=actual_zero_stable_critical_bound P G (u0+v0) (g-deficit)
  (capDegreesOf S U e) (stableDegreesOf S U e) hq hq2 L0 hL0
 let X:Set (Fin r→ℝ):={x|∀f,x f∈Icc (0:ℝ) L0}
 let F:=fun x:Fin r→ℝ=>classifiedGraphSeries P G (u0+v0) 0 (g-deficit)
  (capDegreesOf S U e) (stableDegreesOf S U e) (capLengthsOf S U e x) (stableLengthsOf S U e x)
 obtain ⟨K,hK,hBound⟩:=critical_power_actual_parent_bound P G g (∑i∈U,d i) U.card hc1
  X F (-3/2) D hD (fun x hx n=>hCoeff _ _ (fun _ _=>hx _) n)
 let R:ℝ:=rootBoxConstant P G S U h d L0+1
 let Q:ℝ:=(2*Real.pi^2)^(-(r:ℤ))/(∏i∈U,((d i).factorial:ℝ))
 have hR:0<R:=by dsimp [R];linarith [rootBoxConstant_nonneg P G S U h d L0]
 have hQ:0<Q:=by dsimp [Q];positivity
 refine ⟨Q*R*K,mul_pos (mul_pos hQ hR) hK,?_⟩
 filter_upwards [hBound,eventually_ge_atTop (max (∑i∈U,d i) 3)] with n hn hLarge
 intro x hx
 have hn1:1≤n:=by have:3≤n:=(le_max_right _ _).trans hLarge;omega
 have hParent:Stable g n:=by have:3≤n:=(le_max_right _ _).trans hLarge;unfold Stable;omega
 have hN:(∑i∈U,d i)≤n:=(le_max_left _ _).trans hLarge
 have ht:=hn x hx
 have hb:=actual_rootVolumeProduct_box P G S U h d hRoot L0 hL0 x hx
 have hBox:rootVolumeProduct P G S U h d x≤R:=hb.2.trans (by dsimp [R];linarith)
 have he:=actual_classified_profile_parent_ratio S U e P G hS h d g n hn1 hParent hRoot hN x
  (fun f=>(hx f).1)
 by_cases hdg:deficit≤g
 · rw [ite_eq_left hdg] at he
   have hEq:(profileKernel P G S U h d g n
     (actualProfileAllocations S U e (g-genusDeficit r q U h)) x/cuspVolume G g n)/(n:ℝ)^U.card=
    (Q*rootVolumeProduct P G S U h d x)*
     (((n:ℝ)*PowerSeries.coeff (n-∑i∈U,d i) (F x)/
        realCoeff (iteratedDeriv 1 (Phi P g)) (n-1))/(n:ℝ)^U.card):=by
    rw [he]
    dsimp only [Q,F,deficit]
    ring
   rw [hEq]
   refine ⟨mul_nonneg (mul_nonneg hQ.le hb.1) ht.1,?_⟩
   calc
    _≤(Q*R)*(K*Real.rpow ((n:ℝ)+1) (-3/2-(5*(g:ℝ)-5)/2-(U.card-1:ℕ))):=
     mul_le_mul (mul_le_mul_of_nonneg_left hBox hQ.le) ht.2 ht.1 (mul_nonneg hQ.le hR.le)
    _=_:=by ring
 · rw [ite_eq_right hdg] at he
   rw [he,zero_div]
   exact ⟨le_rfl,mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)⟩

/-- For EVERY fixed positive genus the completely unstable original
physical profile vanishes after the source n^c normalization, uniformly
on the entire physical box, including zero boundary lengths. -/
theorem actual_zero_stable_physical_profile_fixed_genus
 (P:PsiTheory)(G:WeilPeterssonGeometry.{u,v} P)
 {r q u0 v0:ℕ}(S:CutSkeleton r q)(hS:S.Connected)(U:Finset (Fin q))
 (e:Fin (Finset.univ\U).card≃Fin (u0+v0+0))
 (hCaps:capDegreesOf S U e=capDegrees u0 v0)(hc:U.card=1∨U.card=2)
 (h d:Fin q→ℕ)(hRoot:∀i∈U,Stable (h i) (S.degree i+d i))
 (g:ℕ)(hg:1≤g)(L0:ℝ)(hL0:0≤L0):
 TendstoUniformlyOn (fun n:ℕ=>fun x:Fin r→ℝ=>
  (profileKernel P G S U h d g n
    (actualProfileAllocations S U e (g-genusDeficit r q U h)) x/cuspVolume G g n)/(n:ℝ)^U.card)
  (fun _=>0) atTop {x|∀f,x f∈Icc (0:ℝ) L0}:=by
 obtain ⟨C,hC,hBound⟩:=actual_zero_stable_physical_profile_bound P G S hS U e hCaps hc
  h d hRoot g L0 hL0
 let B:ℝ:=3/2+(5*(g:ℝ)-5)/2+(U.card-1:ℕ)
 have hgR:(1:ℝ)≤g:=by exact_mod_cast hg
 have hB:0<B:=by
  have hCard:0≤((U.card-1:ℕ):ℝ):=Nat.cast_nonneg _
  dsimp [B]
  linarith
 have hNat:Tendsto (fun n:ℕ=>(n:ℝ)+1) atTop atTop:=by
  simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one] using
   (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 1)
 have hDecay:Tendsto (fun n:ℕ=>C*Real.rpow ((n:ℝ)+1) (-B)) atTop (𝓝 0):=by
  simpa only [Function.comp_def,Real.rpow_eq_pow,mul_zero] using
   ((tendsto_rpow_neg_atTop hB).comp hNat).const_mul C
 apply Metric.tendstoUniformlyOn_iff.mpr
 intro eps heps
 filter_upwards [hBound,hDecay.eventually (eventually_lt_nhds heps)] with n hn hsmall
 intro x hx
 have hb:=hn x hx
 have hE:-3/2-(5*(g:ℝ)-5)/2-(U.card-1:ℕ)= -B:=by dsimp [B];ring
 have hUp:(profileKernel P G S U h d g n
    (actualProfileAllocations S U e (g-genusDeficit r q U h)) x/cuspVolume G g n)/(n:ℝ)^U.card<eps:=by
  rw [hE] at hb
  exact hb.2.trans_lt hsmall
 simpa only [Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg hb.1] using hUp

end WP.V5.FixedZeroProfile
