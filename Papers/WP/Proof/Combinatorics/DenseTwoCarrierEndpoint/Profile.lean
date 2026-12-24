import Papers.WP.Proof.Combinatorics.DenseTwoCarrierEndpoint.Cancellation
import Papers.WP.Proof.Combinatorics.ProfilePower.Profile

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open scoped BigOperators Classical Topology
universe u v
namespace WP.V5.DenseTwoCarrier
open Set Filter WP.External WP.RandomGeometry WP.Critical WP.V5.DenseGeometry
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.RootedProfile WP.V5.Stage1.ProfilePower
open WP.V5.Stage1.ActualBoundaryGraph WP.V5.Stage1.CarrierCut
open WP.V5.Stage1.ClassifiedCoefficient WP.V5.Stage1.ClassifiedWeight
variable {r q u0 v0 w : ℕ}

/-- The actual SAME-G complete two-carrier profile, in source n² scale,
obeys the original endpoint g-power and epsilon-power. Constants precede
ALL g,n and ALL physical lengths in the complete fixed box. -/
theorem actual_two_carrier_profile_endpoint
    (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (S : CutSkeleton r q) (hS : S.Connected) (U : Finset (Fin q))
    (e : Fin (Finset.univ\U).card ≃ Fin (u0+v0+w))
    (hCaps : capDegreesOf S U e=capDegrees u0 v0) (hc : U.card=2) (hw : 1 ≤ w)
    (hCover : ∀f : Fin r,S.edgeVertex (f,0)∈U ∨ S.edgeVertex (f,1)∈U)
    (h d : Fin q → ℕ) (hRoot : ∀i∈U,Stable (h i) (S.degree i+d i))
    (L0 : ℝ) (hL0 : 0 ≤ L0) :
    ∃ C M x0 : ℝ, 0<C ∧ 0<M ∧ 0<x0 ∧ x0<xCritical ∧ ∀ g n : ℕ,
      graphGenusThreshold (∑i∈U,h i) (carrierSlots S.emptyCuspData U)
        (S.emptyCuspData.internalEdges U).card u0 v0 w U.card ≤ g →
      (∑i∈U,d i) ≤ n → M ≤ min (2*(g:ℝ)-1) ((n-1:ℕ):ℝ) →
      primitiveSaddleX g n∈Ioo x0 xCritical →
      ∀x : Fin r → ℝ,(∀f,x f∈Icc (0:ℝ) L0) →
      0 ≤ (profileKernel P G S U h d g n
        (actualProfileAllocations S U e (g-genusDeficit r q U h)) x/cuspVolume G g n)/(n:ℝ)^2 ∧
      (profileKernel P G S U h d g n
        (actualProfileAllocations S U e (g-genusDeficit r q U h)) x/cuspVolume G g n)/(n:ℝ)^2  ≤ 
      C*(g:ℝ)^(3-2*(((∑i∈U,h i):ℕ):ℤ)-(carrierSlots S.emptyCuspData U:ℤ)+(u0:ℤ)-(w:ℤ)) *
        Real.rpow (1-primitiveSaddleX g n/xCritical)
          ((5*(((∑i∈U,h i):ℕ):ℝ)+3*((carrierSlots S.emptyCuspData U:ℝ)-(u0:ℝ)-2)-
            ((S.emptyCuspData.internalEdges U).card:ℝ)-(v0:ℝ))/2) := by
  have hU : U.Nonempty := Finset.card_pos.mp (by omega)
  have hp : ∀i,1 ≤ stableDegreesOf S U e i := by
    intro i
    exact WP.V5.Stage1.RootedTransfer.outsideDegrees_positive S hS U hU _
  let p : ℕ := ∑i,stableDegreesOf S U e i
  have hp1 : 1 ≤ p := by
    let i : Fin w := ⟨0,by omega⟩
    exact (hp i).trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  have hslots := source_slots S U e hCaps hCover
  obtain ⟨K,x0,hK,hx0,hx0c,hParam⟩ := two_carrier_parameter_budget
    (∑i∈U,h i) (carrierSlots S.emptyCuspData U) (S.emptyCuspData.internalEdges U).card
      u0 v0 p (∑i∈U,d i) hp1 hslots
  obtain ⟨B,M,hB,hM,hRaw⟩ := actual_profile_kernel_fixed_profile P G S hS U e hCaps
    (Or.inr hc) hCover h d hRoot L0 hL0
  refine ⟨B*K,M,x0,mul_pos hB hK,hM,hx0,hx0c,?_⟩
  intro g n hg ha hsize hx x hbox
  have hb := hRaw g n hg ha hsize x hbox
  have hgr : 0<(g:ℝ) := by
    have hh := hM.trans_le (hsize.trans (min_le_left _ _))
    linarith
  have hnr : 0<(n:ℝ) := by
    have hh := hM.trans_le (hsize.trans (min_le_right _ _))
    have hi : 0<n-1 := by exact_mod_cast hh
    exact_mod_cast (show 0<n by omega)
  let ex : ℤ := 3-2*(((∑i∈U,h i):ℕ):ℤ)-(carrierSlots S.emptyCuspData U:ℤ)+(u0:ℤ)-(w:ℤ)
  have hpower : 0 ≤ (g:ℝ)^ex := (zpow_pos hgr _).le
  have hg1 : 1 ≤ g := by
    have hh : 0<g := by exact_mod_cast hgr
    omega
  have hn2 : 2 ≤ n := by
    have hh := hM.trans_le (hsize.trans (min_le_right _ _))
    have hi : 0<n-1 := by exact_mod_cast hh
    omega
  have ht := hParam g n hg1 hn2 hx
  have hfac : sourceParameterFactor (∑i∈U,h i) (carrierSlots S.emptyCuspData U)
      (S.emptyCuspData.internalEdges U).card u0 v0 2 (∑i∈U,d i) (primitiveSaddleX g n)*(g:ℝ)/(n:ℝ) ≤
      K*Real.rpow (1-primitiveSaddleX g n/xCritical)
        ((5*(((∑i∈U,h i):ℕ):ℝ)+3*((carrierSlots S.emptyCuspData U:ℝ)-(u0:ℝ)-2)-
          ((S.emptyCuspData.internalEdges U).card:ℝ)-(v0:ℝ))/2) := by
    apply le_trans _ ht
    apply div_le_div_of_nonneg_right _ hnr.le
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg _)
  have hgp : (g:ℝ)^(2*(U.card:ℤ)-2*(((∑i∈U,h i):ℕ):ℤ)-
      (carrierSlots S.emptyCuspData U:ℤ)+(u0:ℤ)-(w:ℤ))=(g:ℝ)^ex*(g:ℝ) := by
    calc
      _ = (g:ℝ)^(ex+1) := by
        congr 1
        dsimp only [ex]
        rw [hc]
        ring
      _ = _ := by rw [zpow_add₀ hgr.ne',zpow_one]
  refine ⟨div_nonneg hb.2.1 (sq_nonneg (n:ℝ)),?_⟩
  calc
    _  ≤  (B*(n:ℝ)*(primitiveSaddleX g n)^((((∑i∈U,d i):ℕ):ℤ)-1)*
        patternScale (∑i∈U,h i) (carrierSlots S.emptyCuspData U)
          (S.emptyCuspData.internalEdges U).card u0 v0 w U.card g (primitiveSaddleX g n))/(n:ℝ)^2 :=
      div_le_div_of_nonneg_right hb.2.2 (sq_nonneg (n:ℝ))
    _ = B*(sourceParameterFactor (∑i∈U,h i) (carrierSlots S.emptyCuspData U)
        (S.emptyCuspData.internalEdges U).card u0 v0 2 (∑i∈U,d i) (primitiveSaddleX g n)*(g:ℝ)/(n:ℝ))*(g:ℝ)^ex := by
      unfold patternScale
      rw [hgp]
      unfold sourceParameterFactor
      rw [hc]
      simp only [Nat.cast_ofNat]
      field_simp [hnr.ne']
    _  ≤  B*(K*Real.rpow (1-primitiveSaddleX g n/xCritical)
        ((5*(((∑i∈U,h i):ℕ):ℝ)+3*((carrierSlots S.emptyCuspData U:ℝ)-(u0:ℝ)-2)-
          ((S.emptyCuspData.internalEdges U).card:ℝ)-(v0:ℝ))/2))*(g:ℝ)^ex :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac hB.le) hpower
    _ = _ := by dsimp only [ex];ring

end WP.V5.DenseTwoCarrier
