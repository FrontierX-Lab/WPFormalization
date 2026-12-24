import Papers.WP.Proof.Coefficients.V5FixedGenusClassified.Source
import Papers.WP.Proof.Coefficients.ClassifiedWeight.Identification

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
universe u v
open Filter Set
open scoped Topology BigOperators
namespace WP.V5.FixedGenusClassified
open WP WP.External WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.ActualBoundaryGraph
open WP.V5.Stage1.ClassifiedWeight WP.V5.Stage1.ClassifiedCoefficient
open WP.V5.Stage1.GraphCoefficient WP.V5.Stage1.GraphLabels WP.V5.Stage1.CarrierBox

/-- The source's TRUE fixed-genus actual labelled graph-volume bound,
including the full finite exterior genus/cusp allocation sum, every
physical carrier volume, and the exact P/factorial prefactor. No
large-genus/saddle threshold remains. Normal fixed graph data and the
untruncated Euler genus deficit are preserved. -/
theorem actual_classified_weight_fixed_genus (P:PsiTheory)
 (G:WeilPeterssonGeometry.{u,v} P)(g h0 k sigma u0 v0 w c:ℕ)
 (p:Fin w→ℕ)(h ac kc:Fin c→ℕ)(hc:c=1∨c=2)(hw:0<w)(hp:∀i,1≤p i)
 (hgenus:(∑i,h i)=h0)(hCarrierSlots:(∑i,kc i)=k)
 (hCarrier:∀i,Stable (h i) (ac i+kc i))
 (hslots:(∑i,p i)+u0+2*v0+2*sigma=k)
 (hconnected:u0+v0+w+c≤k-sigma+1)
 (hg:fixedGraphGenusDeficit h0 k sigma (u0+v0+w) c≤g)(L0:ℝ)(hL0:0≤L0):
 ∃C:ℝ,0<C ∧∀ᶠn:ℕ in atTop,
  ∀(Lc:∀i,Fin (capDegrees u0 v0 i)→ℝ)(Ls:∀i,Fin (p i)→ℝ)(R:∀i,Fin (kc i)→ℝ),
  (∀i j,Lc i j∈Icc (0:ℝ) L0)→(∀i j,Ls i j∈Icc (0:ℝ) L0)→
  (∀i j,R i j∈Icc (0:ℝ) L0)→
  0≤classifiedLabeledWeight P G h0 k sigma u0 v0 w c p h ac kc g n Lc Ls R/(n:ℝ)^c ∧
  classifiedLabeledWeight P G h0 k sigma u0 v0 w c p h ac kc g n Lc Ls R/(n:ℝ)^c≤
   C*Real.rpow ((n:ℝ)+1) (-(5*(h0:ℝ)+3*((k:ℝ)-u0-c)-sigma-v0)/2):=by
 let d:=fixedGraphGenusDeficit h0 k sigma (u0+v0+w) c
 have hPair:sigma≤k:=by omega
 have hd:=connected_genus_deficit_eq h0 k sigma (u0+v0+w) c hPair hconnected
 have hEuler:((g-d:ℕ):ℤ)+h0+k-sigma+1=(g:ℤ)+u0+v0+w+c:=by
  have hdZ:=congrArg (fun n:ℕ=>(n:ℤ)) hd
  have hN:((g-d:ℕ):ℤ)+(d:ℤ)=(g:ℤ):=by exact_mod_cast Nat.sub_add_cancel hg
  push_cast at hdZ
  omega
 obtain ⟨K,hK,hCoeff⟩:=actual_fixed_genus_carrier_power_bound P G g (g-d) h0 k sigma u0 v0 w
  (∑i,ac i) c hc hw p hp hEuler hslots L0 hL0
 obtain ⟨V,hV,hVolume⟩:=normalized_carrier_box_uniform P G h ac kc hCarrier L0 hL0
 let Q:ℝ:=(2*Real.pi^2)^((sigma:ℤ)-(k:ℤ))/(∏i,((ac i).factorial:ℝ))
 have hQ:0<Q:=by dsimp only [Q];positivity
 refine ⟨Q*V*K,mul_pos (mul_pos hQ hV) hK,?_⟩
 filter_upwards [hCoeff,eventually_ge_atTop (max (∑i,ac i) 3)] with n hn hLarge
 intro Lc Ls R hLc hLs hR
 have hn1:1≤n:=by have:3≤n:=(le_max_right _ _).trans hLarge;omega
 have hParent:Stable g n:=by have:3≤n:=(le_max_right _ _).trans hLarge;unfold Stable;omega
 have ha0:(∑i,ac i)≤n:=(le_max_left _ _).trans hLarge
 have hCf:=hn Lc Ls hLc hLs
 have hCar:=hVolume R hR
 have hIdent:=classified_labeled_weight_coefficient P G h0 k sigma u0 v0 w c p h ac kc
  hgenus hCarrierSlots hslots hconnected g n hn1 hParent ha0 hCarrier hg Lc Ls R
 have hEq:classifiedLabeledWeight P G h0 k sigma u0 v0 w c p h ac kc g n Lc Ls R/(n:ℝ)^c=
  (Q*normalizedCarrierVolumeProduct P G h ac kc R)*
   (((n:ℝ)*PowerSeries.coeff (n-∑i,ac i)
     (classifiedGraphSeries P G (u0+v0) w (g-d) (capDegrees u0 v0) p Lc Ls)/
      realCoeff (iteratedDeriv 1 (Phi P g)) (n-1))/(n:ℝ)^c):=by
  rw [hIdent]
  dsimp only [Q,d]
  ring
 rw [hEq]
 refine ⟨mul_nonneg (mul_nonneg hQ.le hCar.1) hCf.1,?_⟩
 calc
  _≤(Q*V)*(K*Real.rpow ((n:ℝ)+1) (-(5*(h0:ℝ)+3*((k:ℝ)-u0-c)-sigma-v0)/2)):=
   mul_le_mul (mul_le_mul_of_nonneg_left hCar.2 hQ.le) hCf.2 hCf.1 (mul_nonneg hQ.le hV.le)
  _=_:=by ring

end WP.V5.FixedGenusClassified
