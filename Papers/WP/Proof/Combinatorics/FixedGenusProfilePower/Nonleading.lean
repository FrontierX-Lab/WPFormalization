import Papers.WP.Proof.Combinatorics.FixedGenusProfilePower.Profile
import Papers.WP.Proof.Coefficients.V5FixedGenusProfiles.Loss

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open scoped BigOperators Classical Topology
universe u v
namespace WP.V5.FixedProfile
open Set Filter WP WP.External WP.Critical
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.RootedProfile WP.V5.Stage1.CarrierCut
open WP.V5.Stage1.GraphCoefficient WP.V5.Stage1.ActualBoundaryGraph WP.V5.Stage1.BoundaryGraph
open WP.V5.Stage1.ProfilePower WP.V5.FixedGenusProfiles

/-- Every original nonleading stable profile vanishes in the source n^c
normalization at EVERY fixed parent genus, uniformly on the complete
physical edge box. Nonleading is the original numerical equality-case
complement, not an estimate or a Source field. -/
theorem actual_nonleading_physical_profile_fixed_genus
 (P:PsiTheory)(G:WeilPeterssonGeometry.{u,v} P)
 {r q u0 v0 w:ℕ}(S:CutSkeleton r q)(hS:S.Connected)(U:Finset (Fin q))
 (e:Fin (Finset.univ\U).card≃Fin (u0+v0+w))
 (hCaps:capDegreesOf S U e=capDegrees u0 v0)(hc:U.card=1∨U.card=2)(hw:0<w)
 (hCover:∀f:Fin r,S.edgeVertex (f,0)∈U∨S.edgeVertex (f,1)∈U)
 (h d:Fin q→ℕ)(hRoot:∀i∈U,Stable (h i) (S.degree i+d i))
 (hNon:¬((∑i∈U,h i)=0 ∧ v0=0 ∧ w=1 ∧ (S.emptyCuspData.internalEdges U).card=0 ∧
   carrierSlots S.emptyCuspData U=u0+U.card))
 (g:ℕ)(L0:ℝ)(hL0:0≤L0):
 TendstoUniformlyOn (fun n:ℕ=>fun x:Fin r→ℝ=>
  (profileKernel P G S U h d g n
    (actualProfileAllocations S U e (g-genusDeficit r q U h)) x/cuspVolume G g n)/(n:ℝ)^U.card)
  (fun _=>0) atTop {x|∀f,x f∈Icc (0:ℝ) L0}:=by
 let h0:ℕ:=∑i∈U,h i
 let k:ℕ:=carrierSlots S.emptyCuspData U
 let sigma:ℕ:=(S.emptyCuspData.internalEdges U).card
 let B:ℝ:=(5*(h0:ℝ)+3*((k:ℝ)-u0-U.card)-sigma-v0)/2
 have hSlots:=source_slots S U e hCaps hCover
 have hPair:sigma≤k:=by dsimp [sigma,k];omega
 have hConnected:=source_connected S U e hS hCover
 have hLoss:=fixed_genus_loss_bounds h0 k sigma u0 v0 w U.card (by omega) hPair hConnected
 have hB0:0≤B:=hLoss.2.1
 have hBne:B≠0:=by
  intro hz
  exact hNon (hLoss.2.2.mp hz)
 have hBpos:0<B:=lt_of_le_of_ne hB0 (Ne.symm hBne)
 obtain ⟨C,hC,hBound⟩:=actual_physical_profile_fixed_genus_bound P G S hS U e hCaps hc hw hCover
  h d hRoot g L0 hL0
 have hNat:Tendsto (fun n:ℕ=>(n:ℝ)+1) atTop atTop:=by
  simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one] using
   (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 1)
 have hDecay:Tendsto (fun n:ℕ=>C*Real.rpow ((n:ℝ)+1) (-B)) atTop (𝓝 0):=by
  simpa only [Function.comp_def,Real.rpow_eq_pow,mul_zero] using
   ((tendsto_rpow_neg_atTop hBpos).comp hNat).const_mul C
 apply Metric.tendstoUniformlyOn_iff.mpr
 intro eps heps
 filter_upwards [hBound,hDecay.eventually (eventually_lt_nhds heps)] with n hn hsmall
 intro x hx
 have hb:=hn x hx
 have hE:-(5*(h0:ℝ)+3*((k:ℝ)-u0-U.card)-sigma-v0)/2= -B:=by dsimp [B];ring
 change C*Real.rpow ((n:ℝ)+1) (-B)<eps at hsmall
 have hUp:(profileKernel P G S U h d g n
    (actualProfileAllocations S U e (g-genusDeficit r q U h)) x/cuspVolume G g n)/(n:ℝ)^U.card<eps:=by
  have hh:=hb.2
  change _≤C*Real.rpow ((n:ℝ)+1) (-(5*(h0:ℝ)+3*((k:ℝ)-u0-U.card)-sigma-v0)/2) at hh
  rw [hE] at hh
  exact hh.trans_lt hsmall
 simpa only [Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg hb.1] using hUp

end WP.V5.FixedProfile
