import Papers.WP.Proof.Combinatorics.DenseTwoCarrierEndpoint.Profile
import Papers.WP.Proof.Combinatorics.RootedNonleading.Global
import Papers.WP.Proof.RandomGeometry.V5Dense.DenseEndpointVariance

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open scoped BigOperators Classical Topology
universe u v
namespace WP.V5.DenseTwoCarrier
open Set Filter WP.External WP.RandomGeometry WP.Critical WP.V5.DenseGeometry WP.V5.DenseShifts
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.RootedProfile WP.V5.Stage1.ProfilePower
open WP.V5.Stage1.ActualBoundaryGraph WP.V5.Stage1.CarrierCut WP.V5.Stage1.ProfileAggregate
open WP.V5.Stage1.ClassifiedCoefficient WP.V5.Stage1.RootedNonleading WP.V5.Stage1.ProfileCover
open WP.V5.Stage1.ProfileNonleading
variable {r q : ℕ}

/-- Every original nonleading stable profile is o(n²) in the dense endpoint,
with the true complete genus/cusp allocations and physical lengths retained. -/
theorem actual_two_carrier_nonleading_profile_dense_moving
    (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (S : CutSkeleton r q) (hS : S.Connected) (U : Finset (Fin q)) (hc : U.card=2)
    (hCover : ∀f : Fin r,S.edgeVertex (f,0)∈U ∨ S.edgeVertex (f,1)∈U)
    (h d : Fin q → ℕ) (hRoot : ∀i∈U,Stable (h i) (S.degree i+d i))
    (p : nonleadingProfiles S U h)
    (n : ℕ → ℕ) (hn : DenseGrowth n) (L0 : ℝ) (hL0 : 0 ≤ L0)
    (xs : ℕ → Fin r → ℝ) (hbox : ∀g e,xs g e∈Icc (0:ℝ) L0) :
    Tendsto (fun g =>
      (profileKernel P G S U h d g (n g)
        (actualProfileAllocations S U p.val.order (g-genusDeficit r q U h)) (xs g)/
          cuspVolume G g (n g))/(n g:ℝ)^2) atTop (𝓝 0) := by
  have hU : U.Nonempty := Finset.card_pos.mp (by omega)
  have hp : ProfileIndex.Valid S U p.val :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp p.property).1).1).2
  have hw : 1 ≤ p.val.stable := (Finset.mem_filter.mp (Finset.mem_filter.mp p.property).1).2
  obtain ⟨C,M,x0,hC,hM,hx0,hx0c,hBound⟩ := actual_two_carrier_profile_endpoint
    P G S hS U p.val.order hp hc hw hCover h d hRoot L0 hL0
  let ex : ℤ := 3-2*(((∑i∈U,h i):ℕ):ℤ)-(carrierSlots S.emptyCuspData U:ℤ)+
    (p.val.one:ℤ)-(p.val.stable:ℤ)
  have hNeg : ex<0 := by
    have hh := nonleading_sourceExponent_le S hS U h p.val hCover hw (Finset.mem_filter.mp p.property).2
    unfold sourceExponent at hh
    rw [hc] at hh
    dsimp only [ex]
    omega
  have hRate := ((tendsto_zpow_atTop_zero hNeg).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun g:ℕ => (g:ℝ)) atTop atTop)).const_mul C
  simp only [mul_zero] at hRate
  have hSaddle := (dense_saddle_tendsto_left n hn).mono_right nhdsWithin_le_nhds
  have hNear := hSaddle.eventually_const_lt hx0c
  have hSlots := source_slots S U p.val.order hp hCover
  have hp1 : ∀i,1 ≤ stableDegreesOf S U p.val.order i := by
    intro i
    exact WP.V5.Stage1.RootedTransfer.outsideDegrees_positive S hS U hU _
  have hpSum : 1 ≤ ∑i,stableDegreesOf S U p.val.order i := by
    let i : Fin p.val.stable := ⟨0,by omega⟩
    exact (hp1 i).trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  have hConn := source_connected S U p.val.order hS hCover
  rw [hc] at hConn
  have hBpos := (two_carrier_cusp_exponent (∑i∈U,h i) (carrierSlots S.emptyCuspData U)
    (S.emptyCuspData.internalEdges U).card p.val.one p.val.two p.val.stable _
      hpSum hw hSlots hConn).1
  apply squeeze_zero_norm' _ hRate
  filter_upwards [eventually_ge_atTop (max (profileThreshold S U h p.val) (Nat.ceil M+2)),
    (dense_cusps_tendsto n hn).eventually_ge_atTop (max (∑i∈U,d i) (Nat.ceil M+2)),hNear]
      with g hg hng hx0g
  have hgT : profileThreshold S U h p.val ≤ g := (le_max_left _ _).trans hg
  have hgM : Nat.ceil M+2 ≤ g := (le_max_right _ _).trans hg
  have hnA : (∑i∈U,d i) ≤ n g := (le_max_left _ _).trans hng
  have hnM : Nat.ceil M+2 ≤ n g := (le_max_right _ _).trans hng
  have hsize : M ≤ min (2*(g:ℝ)-1) ((n g-1:ℕ):ℝ) := by
    have hm := Nat.le_ceil M
    have hgR : (Nat.ceil M:ℝ)+2 ≤ g := by exact_mod_cast hgM
    exact le_min (by linarith) (hm.trans (by exact_mod_cast (show Nat.ceil M ≤ n g-1 by omega)))
  have hg1 : 1 ≤ g := by omega
  have hn2 : 2 ≤ n g := by omega
  have hx := general_planar_saddle_mem g (n g) hg1 hn2
  have hb := hBound g (n g) hgT hnA hsize ⟨hx0g,hx.2⟩ (xs g) (hbox g)
  have heps : 0 ≤ 1-primitiveSaddleX g (n g)/xCritical ∧
      1-primitiveSaddleX g (n g)/xCritical ≤ 1 := by
    constructor
    · exact (sub_pos.mpr ((div_lt_one Analysis.xCritical_pos_parameter).mpr hx.2)).le
    · linarith [div_pos hx.1 Analysis.xCritical_pos_parameter]
  have hrpow := Real.rpow_le_one heps.1 heps.2 hBpos
  rw [Real.norm_eq_abs,abs_of_nonneg hb.1]
  exact hb.2.trans (by
    simpa only [ex,mul_one,Function.comp_apply,Real.rpow_eq_pow] using mul_le_mul_of_nonneg_left hrpow
      (mul_nonneg hC.le (zpow_pos (by exact_mod_cast (show 0<g by omega)) _).le))

/-- The complete original nonleading cusp/genus kernel is o(n²). The
finite source-profile cover is the existing actual cover; no bound on a
g-dependent profile count or classification conclusion is assumed. -/
theorem actual_two_carrier_nonleading_dense_moving
    (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (S : CutSkeleton r q) (hS : S.Connected) (U : Finset (Fin q)) (hc : U.card=2)
    (hCover : ∀f : Fin r,S.edgeVertex (f,0)∈U ∨ S.edgeVertex (f,1)∈U)
    (h d : Fin q → ℕ) (hRoot : ∀i∈U,Stable (h i) (S.degree i+d i))
    (n : ℕ → ℕ) (hn : DenseGrowth n) (L0 : ℝ) (hL0 : 0 ≤ L0)
    (xs : ℕ → Fin r → ℝ) (hbox : ∀g e,xs g e∈Icc (0:ℝ) L0) :
    Tendsto (fun g =>
      (nonleadingKernel (G:=G) S U h d (xs g) (g:=g) (n:=n g)/cuspVolume G g (n g))/(n g:ℝ)^2)
        atTop (𝓝 0) := by
  have hU : U.Nonempty := Finset.card_pos.mp (by omega)
  have hs := tendsto_finsetSum (Finset.univ : Finset (nonleadingProfiles S U h))
    (fun p _ => actual_two_carrier_nonleading_profile_dense_moving P G S hS U hc hCover h d hRoot p n hn L0 hL0 xs hbox)
  simp only [Finset.sum_const_zero] at hs
  apply squeeze_zero_norm' _ hs
  filter_upwards [eventually_ge_atTop (genusDeficit r q U h+1)] with g hg
  have hN : 0 ≤ nonleadingKernel (G:=G) S U h d (xs g) (g:=g) (n:=n g) := by
    unfold nonleadingKernel
    apply Finset.sum_nonneg
    intro a _
    unfold rootCuspKernel
    apply Finset.sum_nonneg
    intro sigma _
    split_ifs
    · unfold MulticurveCutData.volumeProduct
      exact Finset.prod_nonneg (fun _ _ => ENNReal.toReal_nonneg)
    · exact le_rfl
  have hnonneg : 0 ≤ (nonleadingKernel (G:=G) S U h d (xs g) (g:=g) (n:=n g)/
      cuspVolume G g (n g))/(n g:ℝ)^2 :=
    div_nonneg (div_nonneg hN (show 0 ≤ cuspVolume G g (n g) from ENNReal.toReal_nonneg)) (sq_nonneg (n g:ℝ))
  rw [Real.norm_eq_abs,abs_of_nonneg hnonneg]
  have hh := div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (nonleading_kernel_le_profiles G S hS U hU h d g (n g) (by omega) (xs g))
      (show 0 ≤ cuspVolume G g (n g) from ENNReal.toReal_nonneg)) (sq_nonneg (n g:ℝ))
  simpa only [Finset.sum_div] using hh

end WP.V5.DenseTwoCarrier
