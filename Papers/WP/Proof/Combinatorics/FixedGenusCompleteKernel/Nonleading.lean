import Papers.WP.Proof.Combinatorics.FixedGenusCompleteKernel.Cover
import Papers.WP.Proof.Combinatorics.FixedGenusProfilePower.Nonleading
import Papers.WP.Proof.Combinatorics.FixedGenusProfilePower.ZeroStable

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
open scoped BigOperators Classical Topology
universe u v
namespace WP.V5.FixedComplete
open Set Filter WP WP.External WP.RandomGeometry WP.Critical
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.RootedProfile WP.V5.Stage1.ProfileCover
open WP.V5.Stage1.ProfileAggregate WP.V5.Stage1.ProfileNonleading WP.V5.Stage1.RootedNonleading
open WP.V5.Stage1.ActualBoundaryGraph WP.V5.Stage1.CarrierCut

/-- EVERY nonleading original profile vanishes at fixed positive genus,
including w=0. The original numerical leading conditions are preserved. -/
theorem actual_nonleading_profile_all_w (P:PsiTheory)(G:WeilPeterssonGeometry.{u,v} P)
 {r q u0 v0 w:ℕ}(S:CutSkeleton r q)(hS:S.Connected)(U:Finset (Fin q))
 (e:Fin (Finset.univ\U).card≃Fin (u0+v0+w))
 (hCaps:capDegreesOf S U e=capDegrees u0 v0)(hc:U.card=1∨U.card=2)
 (hCover:∀f:Fin r,S.edgeVertex (f,0)∈U∨S.edgeVertex (f,1)∈U)
 (h d:Fin q→ℕ)(hRoot:∀i∈U,Stable (h i) (S.degree i+d i))
 (hNon:¬((∑i∈U,h i)=0 ∧ v0=0 ∧ w=1 ∧ (S.emptyCuspData.internalEdges U).card=0 ∧
   carrierSlots S.emptyCuspData U=u0+U.card))
 (g:ℕ)(hg:1≤g)(L0:ℝ)(hL0:0≤L0):
 TendstoUniformlyOn (fun n:ℕ=>fun x:Fin r→ℝ=>
  (profileKernel P G S U h d g n
    (actualProfileAllocations S U e (g-genusDeficit r q U h)) x/cuspVolume G g n)/(n:ℝ)^U.card)
  (fun _=>0) atTop {x|∀f,x f∈Icc (0:ℝ) L0}:=by
 cases w with
 | zero=>
   exact WP.V5.FixedZeroProfile.actual_zero_stable_physical_profile_fixed_genus
    P G S hS U e hCaps hc h d hRoot g hg L0 hL0
 | succ w=>
   exact WP.V5.FixedProfile.actual_nonleading_physical_profile_fixed_genus
    P G S hS U e hCaps hc (Nat.succ_pos w) hCover h d hRoot hNon g L0 hL0

/-- COMPLETE original nonleading genus/cusp kernel is o(n^c) at EVERY
fixed positive genus, uniformly on the full physical edge box. No allocation
is discarded at the g=genusDeficit boundary. -/
theorem actual_nonleading_fixed_genus_uniform (P:PsiTheory)(G:WeilPeterssonGeometry.{u,v} P)
 {r q:ℕ}(S:CutSkeleton r q)(hS:S.Connected)(U:Finset (Fin q))
 (hc:U.card=1∨U.card=2)(h d:Fin q→ℕ)
 (hRoot:∀i∈U,Stable (h i) (S.degree i+d i))
 (hCover:∀e:Fin r,S.edgeVertex (e,0)∈U∨S.edgeVertex (e,1)∈U)
 (g:ℕ)(hg:1≤g)(L0:ℝ)(hL0:0≤L0):
 TendstoUniformlyOn (fun n:ℕ=>fun x:Fin r→ℝ=>
  (nonleadingKernel (G:=G) S U h d x (g:=g) (n:=n)/cuspVolume G g n)/(n:ℝ)^U.card)
  (fun _=>0) atTop {x|∀e,x e∈Icc (0:ℝ) L0}:=by
 have hU:U.Nonempty:=Finset.card_pos.mp (by omega)
 have hProfile (p:allNonleadingProfiles S U h):
  TendstoUniformlyOn (fun n:ℕ=>fun x:Fin r→ℝ=>
   (profileKernel P G S U h d g n
    (actualProfileAllocations S U p.val.order (g-genusDeficit r q U h)) x/cuspVolume G g n)/(n:ℝ)^U.card)
   (fun _=>0) atTop {x|∀e,x e∈Icc (0:ℝ) L0}:=by
  have hp:=(Finset.mem_filter.mp p.property)
  have hv:ProfileIndex.Valid S U p.val:=(Finset.mem_filter.mp hp.1).2
  exact actual_nonleading_profile_all_w P G S hS U p.val.order hv hc hCover
   h d hRoot hp.2 g hg L0 hL0
 let D:ℝ:=(Fintype.card (allNonleadingProfiles S U h):ℝ)+1
 have hD:0<D:=by dsimp [D];positivity
 apply Metric.tendstoUniformlyOn_iff.mpr
 intro eps heps
 have hMany:∀ᶠn:ℕ in atTop,∀p:allNonleadingProfiles S U h,
  ∀x∈{x:Fin r→ℝ|∀e,x e∈Icc (0:ℝ) L0},
   dist (0:ℝ) ((profileKernel P G S U h d g n
    (actualProfileAllocations S U p.val.order (g-genusDeficit r q U h)) x/cuspVolume G g n)/(n:ℝ)^U.card)<eps/D:=by
  rw [Filter.eventually_all]
  intro p
  exact Metric.tendstoUniformlyOn_iff.mp (hProfile p) (eps/D) (div_pos heps hD)
 filter_upwards [hMany] with n hn
 intro x hx
 have hNonneg:0≤(nonleadingKernel (G:=G) S U h d x (g:=g) (n:=n)/cuspVolume G g n)/(n:ℝ)^U.card:=by
  apply div_nonneg _ (pow_nonneg (Nat.cast_nonneg _) _)
  apply div_nonneg _ ENNReal.toReal_nonneg
  apply Finset.sum_nonneg
  intro a _
  apply Finset.sum_nonneg
  intro sigma _
  split_ifs
  · unfold MulticurveCutData.volumeProduct
    exact Finset.prod_nonneg (fun _ _=>ENNReal.toReal_nonneg)
  · exact le_rfl
 have hSum:=div_le_div_of_nonneg_right
  (div_le_div_of_nonneg_right (actual_nonleading_kernel_le_all_profiles G S hS U hU h d g n x)
   (show 0≤cuspVolume G g n from ENNReal.toReal_nonneg))
  (pow_nonneg (Nat.cast_nonneg n) U.card)
 simp only [Finset.sum_div] at hSum
 have hTerms:∀p:allNonleadingProfiles S U h,
   (profileKernel P G S U h d g n
    (actualProfileAllocations S U p.val.order (g-genusDeficit r q U h)) x/cuspVolume G g n)/(n:ℝ)^U.card≤eps/D:=by
  intro p
  have hh:=hn p x hx
  rw [Real.dist_eq,zero_sub,abs_neg] at hh
  exact (le_abs_self _).trans hh.le
 have hBound:=hSum.trans (Finset.sum_le_sum (fun p _=>hTerms p))
 simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hBound
 have hFinal:(Fintype.card (allNonleadingProfiles S U h):ℝ)*(eps/D)<eps:=by
  have hEq:D*(eps/D)=eps:=mul_div_cancel₀ eps hD.ne'
  have hEps:0<eps/D:=div_pos heps hD
  dsimp only [D] at hEq ⊢
  nlinarith
 simpa only [Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg hNonneg] using hBound.trans_lt hFinal

end WP.V5.FixedComplete
