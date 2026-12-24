import Papers.WP.Proof.Coefficients.V5FixedGenusClassified.Source
import Papers.WP.Proof.Combinatorics.ProfilePower.Profile

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
open scoped BigOperators Classical Topology
universe u v
namespace WP.V5.FixedProfile
open Set Filter WP WP.External WP.RandomGeometry WP.Critical
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.RootedProfile WP.V5.Stage1.CarrierCut
open WP.V5.Stage1.GraphCoefficient WP.V5.Stage1.ActualBoundaryGraph WP.V5.Stage1.BoundaryGraph
open WP.V5.Stage1.ProfilePower WP.V5.FixedGenusClassified

/-- The ORIGINAL S/U full profile kernel has the fixed-genus n^(-B) bound.
All exterior genus/cusp assignments, original physical slots and both
sides of every loop remain literal. The impossible genus deficit branch
is zero; no large-genus or saddle premise is introduced. -/
theorem actual_physical_profile_fixed_genus_bound
 (P:PsiTheory)(G:WeilPeterssonGeometry.{u,v} P)
 {r q u0 v0 w:ℕ}(S:CutSkeleton r q)(hS:S.Connected)(U:Finset (Fin q))
 (e:Fin (Finset.univ\U).card≃Fin (u0+v0+w))
 (hCaps:capDegreesOf S U e=capDegrees u0 v0)(hc:U.card=1∨U.card=2)(hw:0<w)
 (hCover:∀f:Fin r,S.edgeVertex (f,0)∈U∨S.edgeVertex (f,1)∈U)
 (h d:Fin q→ℕ)(hRoot:∀i∈U,Stable (h i) (S.degree i+d i))
 (g:ℕ)(L0:ℝ)(hL0:0≤L0):
 ∃C:ℝ,0<C ∧∀ᶠn:ℕ in atTop,∀x:Fin r→ℝ,(∀f,x f∈Icc (0:ℝ) L0)→
  0≤(profileKernel P G S U h d g n
    (actualProfileAllocations S U e (g-genusDeficit r q U h)) x/cuspVolume G g n)/(n:ℝ)^U.card ∧
  (profileKernel P G S U h d g n
    (actualProfileAllocations S U e (g-genusDeficit r q U h)) x/cuspVolume G g n)/(n:ℝ)^U.card≤
   C*Real.rpow ((n:ℝ)+1)
    (-(5*(((∑i∈U,h i):ℕ):ℝ)+3*((carrierSlots S.emptyCuspData U:ℝ)-u0-U.card)-
      (S.emptyCuspData.internalEdges U).card-v0)/2):=by
 have hc1:1≤U.card:=by rcases hc with hh|hh <;> omega
 have hU:U.Nonempty:=Finset.card_pos.mp (by omega)
 have hp:∀i,1 ≤ stableDegreesOf S U e i:=fun i=>
  WP.V5.Stage1.RootedTransfer.outsideDegrees_positive S hS U hU _
 have hq:∀i,1≤capDegreesOf S U e i:=by
  intro i
  rw [hCaps]
  exact capDegrees_positive u0 v0 i
 have hq2:∀i,capDegreesOf S U e i≤2:=by
  intro i
  rw [hCaps]
  exact capDegrees_le_two u0 v0 i
 let deficit:=genusDeficit r q U h
 let h0:ℕ:=∑i∈U,h i
 let k:ℕ:=carrierSlots S.emptyCuspData U
 let sigma:ℕ:=(S.emptyCuspData.internalEdges U).card
 have hSlots:=source_slots S U e hCaps hCover
 have hConnected:=source_connected S U e hS hCover
 by_cases hdg:deficit≤g
 · have hPair:sigma≤k:=by dsimp [sigma,k];omega
   have hDef:=connected_genus_deficit_eq h0 k sigma (u0+v0+w) U.card hPair hConnected
   have hdEq:deficit=fixedGraphGenusDeficit h0 k sigma (u0+v0+w) U.card:=
    source_genusDeficit S U e h hCover
   have hEuler:((g-deficit:ℕ):ℤ)+h0+k-sigma+1=(g:ℤ)+u0+v0+w+U.card:=by
    have hDZ:=congrArg (fun n:ℕ=>(n:ℤ)) hDef
    have hN:((g-deficit:ℕ):ℤ)+(deficit:ℤ)=(g:ℤ):=by exact_mod_cast Nat.sub_add_cancel hdg
    rw [←hdEq] at hDZ
    push_cast at hDZ
    omega
   obtain ⟨K,hK,hCoeff⟩:=actual_classified_parent_bound P G g (∑i∈U,d i) U.card hc1
    (u0+v0) w (g-deficit) hw (capDegreesOf S U e) (stableDegreesOf S U e) hq hq2 hp L0 hL0
   let R:ℝ:=rootBoxConstant P G S U h d L0+1
   let Q:ℝ:=(2*Real.pi^2)^(-(r:ℤ))/(∏i∈U,((d i).factorial:ℝ))
   have hR:0<R:=by dsimp [R];linarith [rootBoxConstant_nonneg P G S U h d L0]
   have hQ:0<Q:=by dsimp [Q];positivity
   refine ⟨Q*R*K,mul_pos (mul_pos hQ hR) hK,?_⟩
   filter_upwards [hCoeff,eventually_ge_atTop (max (∑i∈U,d i) 3)] with n hn hLarge
   intro x hx
   have hn1:1≤n:=by have:3≤n:=(le_max_right _ _).trans hLarge;omega
   have hParent:Stable g n:=by have:3≤n:=(le_max_right _ _).trans hLarge;unfold Stable;omega
   have hN:(∑i∈U,d i)≤n:=(le_max_left _ _).trans hLarge
   have ht:=hn (capLengthsOf S U e x) (stableLengthsOf S U e x) (fun _ _=>hx _) (fun _ _=>hx _)
   have hExp:=fixed_genus_carrier_power_identity g (g-deficit) h0 k sigma u0 v0 w U.card
    (stableDegreesOf S U e) hEuler hSlots
   rw [hExp] at ht
   have hb:=actual_rootVolumeProduct_box P G S U h d hRoot L0 hL0 x hx
   have hBox:rootVolumeProduct P G S U h d x≤R:=hb.2.trans (by dsimp [R];linarith)
   have he:=actual_classified_profile_parent_ratio S U e P G hS h d g n hn1 hParent hRoot hN x
    (fun f=>(hx f).1)
   rw [ite_eq_left hdg] at he
   have hEq:(profileKernel P G S U h d g n
     (actualProfileAllocations S U e (g-genusDeficit r q U h)) x/cuspVolume G g n)/(n:ℝ)^U.card=
    (Q*rootVolumeProduct P G S U h d x)*
     (((n:ℝ)*PowerSeries.coeff (n-∑i∈U,d i)
       (classifiedGraphSeries P G (u0+v0) w (g-deficit) (capDegreesOf S U e) (stableDegreesOf S U e)
        (capLengthsOf S U e x) (stableLengthsOf S U e x))/
        realCoeff (iteratedDeriv 1 (Phi P g)) (n-1))/(n:ℝ)^U.card):=by
    rw [he]
    dsimp only [Q,deficit]
    ring
   rw [hEq]
   refine ⟨mul_nonneg (mul_nonneg hQ.le hb.1) ht.1,?_⟩
   calc
    _≤(Q*R)*(K*Real.rpow ((n:ℝ)+1) (-(5*(h0:ℝ)+3*((k:ℝ)-u0-U.card)-sigma-v0)/2)):=
     mul_le_mul (mul_le_mul_of_nonneg_left hBox hQ.le) ht.2 ht.1 (mul_nonneg hQ.le hR.le)
    _=_:=by dsimp only [h0,k,sigma];ring
 · refine ⟨1,by norm_num,?_⟩
   filter_upwards [eventually_ge_atTop (max (∑i∈U,d i) 3)] with n hLarge
   intro x hx
   have hn1:1≤n:=by have:3≤n:=(le_max_right _ _).trans hLarge;omega
   have hParent:Stable g n:=by have:3≤n:=(le_max_right _ _).trans hLarge;unfold Stable;omega
   have hN:(∑i∈U,d i)≤n:=(le_max_left _ _).trans hLarge
   have he:=actual_classified_profile_parent_ratio S U e P G hS h d g n hn1 hParent hRoot hN x
    (fun f=>(hx f).1)
   rw [ite_eq_right hdg] at he
   rw [he,zero_div]
   exact ⟨le_rfl,mul_nonneg zero_le_one (Real.rpow_nonneg (by positivity) _)⟩

end WP.V5.FixedProfile
