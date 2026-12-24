import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.UniformLiteralCutoffChart
import Mathlib.Topology.Compactness.Compact

/-! A finite cover by fixed original bump charts yields normalized
square weights continuous in the physical multiplication norm. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter
open scoped MatrixGroups NNReal UpperHalfPlane Topology

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Spectral.FunnelPingPongProof WP.V5.Spectral.FunnelWaistBorel
open WP.V5.Stage1.MarkedPantsFamilyProposal
open WP.V5.Task2.CriticalMoving WP.Geometry.HyperbolicModel

/-- The sum over the actual original deck group, in its fixed marking. -/
def literalCompactBumpMass {I : Type*} (J : Finset I) (η : I → ℍ → ℝ) (s : ℝ≥0) (z : ℍ) : ℝ :=
  ∑' g : FreeGroup Bool, ∑ j ∈ J, (η j (wordMatrix (s : ℝ) g • z))^2

/-- Squared compact weights in the literal lift of each fixed chart. -/
def literalNormalizedCompactBump {I : Type*} (J : Finset I) (η : I → ℍ → ℝ)
    (ε : ℝ) (i : I) (s : ℝ≥0) (z : ℍ) : ℝ :=
  (η i z)^2 / max ε (literalCompactBumpMass J η s z)

theorem literal_compact_bump_mass_deck_invariant {I : Type*} (J : Finset I) (η : I → ℍ → ℝ)
    (s : ℝ≥0) (g : FreeGroup Bool) (z : ℍ) :
    literalCompactBumpMass J η s (wordMatrix (s : ℝ) g • z) = literalCompactBumpMass J η s z := by
  let F (h : FreeGroup Bool) := ∑ j ∈ J, (η j (wordMatrix (s : ℝ) h • z))^2
  unfold literalCompactBumpMass
  calc
    _ = ∑' h, F ((Equiv.mulRight g) h) := by
      apply tsum_congr
      intro h
      change (∑ j ∈ J, (η j (wordMatrix (s : ℝ) h • (wordMatrix (s : ℝ) g • z)))^2) =
        ∑ j ∈ J, (η j (wordMatrix (s : ℝ) (h*g) • z))^2
      simp only [wordMatrix,map_mul,mul_smul]
    _ = _ := (Equiv.mulRight g).tsum_eq F

/-- On an original injective square, its normalized quotient weight is
the fixed physical pullback. Every other deck representative is outside
the bump support. -/
theorem literal_normalized_bump_projection_readout {I : Type*} (J : Finset I) (η : I → ℍ → ℝ)
    (ε : ℝ) (i : I) (s : ℝ≥0) (V : Set ℍ)
    (hV : InjOn (OrbitSurface.projection (sourceGroup s)) V)
    (hSupp : ∀ w, η i w ≠ 0 → w ∈ V) (z : ℍ) (hz : z ∈ V) :
    (∑' g : FreeGroup Bool, literalNormalizedCompactBump J η ε i s (wordMatrix (s : ℝ) g • z)) =
      literalNormalizedCompactBump J η ε i s z := by
  let : IsCancelSMul (sourceGroup s) ℍ := literalNormalSourceFamily.free s
  rw [tsum_eq_single (1 : FreeGroup Bool)]
  · simp only [wordMatrix,map_one,one_smul]
  · intro g hg
    have h0 : η i (wordMatrix (s : ℝ) g • z) = 0 := by
      by_contra h
      let γ := originalWordEquiv s g
      have hγ : OrbitSurface.projection (sourceGroup s) z =
          OrbitSurface.projection (sourceGroup s) (wordMatrix (s : ℝ) g • z) :=
        (OrbitSurface.projection_eq_iff (sourceGroup s) _ _).mpr ⟨γ,rfl⟩
      have hFix : γ • z = z := (hV hz (hSupp _ h) hγ).symm
      have hOne := IsCancelSMul.eq_one_of_smul hFix
      exact hg ((originalWordEquiv s).injective (hOne.trans ((originalWordEquiv s).map_one).symm))
    simp only [literalNormalizedCompactBump,h0,zero_pow (by decide : (2 : ℕ) ≠ 0),zero_div]

/-- The actual moving quotient total is one wherever the residual
compact piece has a retained lift. On every fixed compact square the
normalized weights converge uniformly, hence in multiplication norm. -/
theorem exists_literal_compact_bump_normalization {I : Type*} (J : Finset I) (η : I → ℍ → ℝ)
    (K L : Set ℍ) (hK : IsCompact K) (hL : IsCompact L) (hKL : K ⊆ L)
    (hη : ∀ i ∈ J, Continuous (η i))
    (hSupp : ∀ i ∈ J, ∀ z, η i z ≠ 0 → z ∈ L)
    (hPos : ∀ z ∈ K, ∃ i ∈ J, 0 < η i z) :
    ∃ ε > (0 : ℝ),
      (∀ s z, z ∈ K → ∑' g : FreeGroup Bool, ∑ i ∈ J,
        literalNormalizedCompactBump J η ε i s (wordMatrix (s : ℝ) g • z) = 1) ∧
      ContinuousOn (fun p : ℝ≥0 × ℍ => literalCompactBumpMass J η p.1 p.2) (univ ×ˢ L) ∧
      (∀ i ∈ J, ContinuousOn (fun p : ℝ≥0 × ℍ => literalNormalizedCompactBump J η ε i p.1 p.2)
        (univ ×ˢ L)) ∧
      ∀ i ∈ J, ∀ s₀ : ℝ≥0, ∀ d > (0 : ℝ), ∀ᶠ s in 𝓝 s₀, ∀ z ∈ L,
        ‖literalNormalizedCompactBump J η ε i s z-literalNormalizedCompactBump J η ε i s₀ z‖ < d := by
  classical
  let W : Set (FreeGroup Bool) := {g | ∃ w ≥ 2, ∃ z ∈ L, sourceHom w g • z ∈ L}
  have hW : W.Finite := normalized_pair_finite_compact_movers_at_endpoint L hL
  let T := hW.toFinset
  let A (z : ℍ) := ∑ i ∈ J, (η i z)^2
  let D (p : ℝ≥0 × ℍ) := ∑ g ∈ T, A (wordMatrix (p.1 : ℝ) g • p.2)
  have hAc : Continuous A := continuous_finsetSum J fun i hi => (hη i hi).pow 2
  have hC (g : FreeGroup Bool) : Continuous (fun p : ℝ≥0 × ℍ => wordMatrix (p.1 : ℝ) g • p.2) :=
    ((wordMatrix_continuous g).comp (continuous_subtype_val.comp continuous_fst)).smul continuous_snd
  have hDc : Continuous D := continuous_finsetSum T fun g _ => hAc.comp (hC g)
  have hRead (s : ℝ≥0) (z : ℍ) (hz : z ∈ L) : literalCompactBumpMass J η s z = D (s,z) := by
    unfold literalCompactBumpMass
    rw [tsum_eq_sum (s := T)]
    intro g hg
    apply Finset.sum_eq_zero
    intro i hi
    have hVal : η i (wordMatrix (s : ℝ) g • z) = 0 := by
      by_contra h
      have hT : g ∈ W := ⟨sourceParameter s,sourceParameter_le s,z,hz,hSupp i hi _ h⟩
      exact hg (hW.mem_toFinset.mpr hT)
    simp only [hVal,zero_pow (by decide : (2 : ℕ) ≠ 0)]
  have hApos (z : ℍ) (hz : z ∈ K) : 0 < A z := by
    obtain ⟨i,hi,hip⟩ := hPos z hz
    exact (sq_pos_of_pos hip).trans_le (Finset.single_le_sum (fun j hj => sq_nonneg (η j z)) hi)
  obtain ⟨ε,hε,hMin⟩ : ∃ ε > (0 : ℝ), ∀ z ∈ K, ε ≤ A z := by
    by_cases h : K.Nonempty
    · obtain ⟨z,hz,hzMin⟩ := hK.exists_isMinOn h hAc.continuousOn
      exact ⟨A z,hApos z hz,hzMin⟩
    · exact ⟨1,zero_lt_one,fun z hz => (h ⟨z,hz⟩).elim⟩
  let E (i : I) (q : ℝ≥0 × ℍ) := (η i q.2)^2 / max ε (D q)
  have hE (i : I) (hi : i ∈ J) : Continuous (E i) :=
    (((hη i hi).comp continuous_snd).pow 2).div (continuous_const.max hDc)
      (fun p => (hε.trans_le (le_max_left _ _)).ne')
  have hEqual (i : I) (s : ℝ≥0) (z : ℍ) (hz : z ∈ L) :
      literalNormalizedCompactBump J η ε i s z = E i (s,z) := by
    unfold literalNormalizedCompactBump E
    rw [hRead s z hz]
  refine ⟨ε,hε,?_,?_,?_,?_⟩
  · intro s z hz
    have hT : (1 : FreeGroup Bool) ∈ T := hW.mem_toFinset.mpr
      ⟨sourceParameter s,sourceParameter_le s,z,hKL hz,by rw [map_one,one_smul]; exact hKL hz⟩
    have hD : ε ≤ literalCompactBumpMass J η s z := by
      rw [hRead s z (hKL hz)]
      refine (hMin z hz).trans ?_
      have h := Finset.single_le_sum (s := T) (f := fun g => A (wordMatrix (s : ℝ) g • z))
        (fun g hg => Finset.sum_nonneg fun i hi => sq_nonneg _) hT
      simpa only [D,wordMatrix,map_one,one_smul] using h
    have hDen : literalCompactBumpMass J η s z ≠ 0 := (hε.trans_le hD).ne'
    calc
      _ = ∑' g : FreeGroup Bool, (∑ i ∈ J, (η i (wordMatrix (s : ℝ) g • z))^2) /
          literalCompactBumpMass J η s z := by
        apply tsum_congr
        intro g
        simp only [literalNormalizedCompactBump,literal_compact_bump_mass_deck_invariant,max_eq_right hD,
          Finset.sum_div]
      _ = _ := by rw [tsum_div_const]; exact div_self hDen
  · exact hDc.continuousOn.congr (fun p hp => hRead p.1 p.2 hp.2)
  · intro i hi
    exact (hE i hi).continuousOn.congr (fun p hp => hEqual i p.1 p.2 hp.2)
  · intro i hi s₀ d hd
    let U : Set (ℍ × ℝ≥0) := {q | ‖E i (q.2,q.1) - E i (s₀,q.1)‖ < d}
    have hOpen : IsOpen U := isOpen_lt
      ((((hE i hi).comp (continuous_snd.prodMk continuous_fst)).sub
        ((hE i hi).comp (continuous_const.prodMk continuous_fst))).norm) continuous_const
    have hMem (z : ℍ) (hz : z ∈ L) : U ∈ 𝓝 z ×ˢ 𝓝 s₀ := by
      rw [← nhds_prod_eq]
      exact hOpen.mem_nhds (by simp only [U,mem_setOf_eq,sub_self,norm_zero,hd])
    obtain ⟨P,hP,Q,hQ,hPQ⟩ := Filter.mem_prod_iff.mp (hL.mem_nhdsSet_prod_of_forall hMem)
    obtain ⟨R,_,hLR,hRP⟩ := mem_nhdsSet_iff_exists.mp hP
    filter_upwards [hQ] with s hs z hz
    have h : (z,s) ∈ U := hPQ ⟨hRP (hLR hz),hs⟩
    rw [hEqual i s z hz,hEqual i s₀ z hz]
    exact h

/-- The phase-chart observation is the unsquared bump. The normalized
partition uses its fourth power, and no division by a bump occurs. -/
theorem exists_literal_compact_fourier_bump_weight {I : Type*} (J : Finset I) (η : I → ℍ → ℝ)
    (δ : I → ℝ) (S : Set ℝ≥0) (coreSq : ℝ≥0 × ℍ → ℝ)
    (K L : Set ℍ) (hK : IsCompact K) (hL : IsCompact L) (hKL : K ⊆ L)
    (hη : ∀ i ∈ J, Continuous (η i)) (hCore : ContinuousOn coreSq (S ×ˢ L))
    (hSupp : ∀ i ∈ J, ∀ z, η i z ≠ 0 → z ∈ L)
    (hPos : ∀ z ∈ K, ∃ i ∈ J, 0 < η i z) :
    let η₂ (i : I) (z : ℍ) := (η i z)^2
    ∃ ε > (0 : ℝ),
      (∀ s z, z ∈ K → ∑' g : FreeGroup Bool, ∑ i ∈ J,
        literalNormalizedCompactBump J η₂ ε i s (wordMatrix (s : ℝ) g • z) = 1) ∧
      ∀ i ∈ J,
        let W (p : ℝ≥0 × ℍ) := ((δ i)^2/p.2.im^2)*coreSq p*(η i p.2)^2 /
          max ε (literalCompactBumpMass J η₂ p.1 p.2)
        ContinuousOn W (S ×ˢ L) ∧
          (∀ p, η i p.2 = 0 → W p = 0) ∧
          ∀ p, W p * (η i p.2)^2 = ((δ i)^2/p.2.im^2)*coreSq p*
            literalNormalizedCompactBump J η₂ ε i p.1 p.2 := by
  dsimp only
  let η₂ (i : I) (z : ℍ) := (η i z)^2
  obtain ⟨ε,hε,hOne,hMass,_,_⟩ := exists_literal_compact_bump_normalization J η₂ K L hK hL hKL
    (fun i hi => (hη i hi).pow 2)
    (fun i hi z hz => hSupp i hi z (fun h => hz (by simp [η₂,h])))
    (fun z hz => by obtain ⟨i,hi,h⟩ := hPos z hz; exact ⟨i,hi,sq_pos_of_pos h⟩)
  refine ⟨ε,hε,hOne,fun i hi => ?_⟩
  have hJ : Continuous (fun p : ℝ≥0 × ℍ => (δ i)^2/p.2.im^2) :=
    continuous_const.div ((UpperHalfPlane.continuous_im.comp continuous_snd).pow 2)
      (fun p => pow_ne_zero _ p.2.im_ne_zero)
  have hC : ContinuousOn (fun _ : ℝ≥0 × ℍ => ε) (S ×ˢ L) := continuousOn_const
  have hDen : ContinuousOn (fun p : ℝ≥0 × ℍ => max ε (literalCompactBumpMass J η₂ p.1 p.2))
      (S ×ˢ L) := hC.sup (hMass.mono (Set.prod_mono (subset_univ _) Subset.rfl))
  refine ⟨((hJ.continuousOn.mul hCore).mul (((hη i hi).comp continuous_snd).pow 2).continuousOn).div
    hDen (fun p _ => (hε.trans_le (le_max_left _ _)).ne'),?_,?_⟩
  · intro p hp
    simp only [hp,zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero,zero_div]
  · intro p
    simp only [literalNormalizedCompactBump]
    ring

end WP.V5.Spectral.SchulzeExact
