import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.LiteralCompactBumpNormalization

/-! The fixed original chart bumps descend to genuine compact quotient
localizers and retain their normalized fourth-power partition. -/

noncomputable section
set_option autoImplicit false

open Set Filter Metric
open scoped MatrixGroups NNReal UpperHalfPlane Topology

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Spectral.FunnelWaistBorel WP.Geometry.HyperbolicModel
open WP.V5.Stage1.MarkedPantsFamilyProposal WP.V5.Spectral.FunnelPingPongProof

private def literalOrbitBumpMass {I : Type*} (J : Finset I) (η : I → ℍ → ℝ)
    (s : ℝ≥0) (q : OrbitSurface (sourceGroup s)) : ℝ :=
  Quotient.liftOn q (literalCompactBumpMass J η s) (fun z w h => by
    obtain ⟨a,ha⟩ := (OrbitSurface.projection_eq_iff (sourceGroup s) z w).mp (Quotient.sound h)
    obtain ⟨g,rfl⟩ := (originalWordEquiv s).surjective a
    change wordMatrix (s : ℝ) g • z = w at ha
    rw [← ha,literal_compact_bump_mass_deck_invariant])

private theorem literalOrbitBumpMass_projection {I : Type*} (J : Finset I) (η : I → ℍ → ℝ)
    (s : ℝ≥0) (z : ℍ) : literalOrbitBumpMass J η s (OrbitSurface.projection (sourceGroup s) z) =
      literalCompactBumpMass J η s z := rfl

private theorem literal_compact_mass_continuous {I : Type*} (J : Finset I) (η : I → ℍ → ℝ)
    (L : Set ℍ) (hL : IsCompact L) (hη : ∀ i ∈ J, Continuous (η i))
    (hSupp : ∀ i ∈ J, ∀ z, η i z ≠ 0 → z ∈ L) :
    Continuous (fun p : ℝ≥0 × ℍ => literalCompactBumpMass J η p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let L' := L ∪ closedBall p.2 1
  have hL' : IsCompact L' := hL.union (isCompact_closedBall _ _)
  obtain ⟨_,_,_,hD,_,_⟩ := exists_literal_compact_bump_normalization J η ∅ L' isCompact_empty
    hL' (empty_subset _) hη (fun i hi z hz => Or.inl (hSupp i hi z hz)) (by simp)
  have hN : univ ×ˢ L' ∈ 𝓝 p := by
    change univ ×ˢ L' ∈ 𝓝 (p.1,p.2)
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod univ_mem (Filter.mem_of_superset (closedBall_mem_nhds p.2 zero_lt_one) subset_union_right)
  exact hD.continuousAt hN

set_option maxHeartbeats 500000 in
private theorem literalOrbitBumpMass_continuous {I : Type*} (J : Finset I) (η : I → ℍ → ℝ)
    (L : Set ℍ) (hL : IsCompact L) (hη : ∀ i ∈ J, Continuous (η i))
    (hSupp : ∀ i ∈ J, ∀ z, η i z ≠ 0 → z ∈ L) (s : ℝ≥0) :
    Continuous (literalOrbitBumpMass J η s) := by
  have h := (literal_compact_mass_continuous J η L hL hη hSupp).comp
    ((continuous_const : Continuous (fun _ : ℍ => s)).prodMk continuous_id)
  refine (OrbitSurface.isOpenQuotientMap_projection (sourceGroup s)).isQuotientMap.continuous_iff.mpr ?_
  simpa only [Function.comp_def,literalOrbitBumpMass_projection,id_eq] using h

private theorem literalOrbitSingleBump_chart {I : Type*} (η : I → ℍ → ℝ) (i : I)
    (s : ℝ≥0) (A : Set ℍ) (hA : InjOn (OrbitSurface.projection (sourceGroup s)) A)
    (hSupp : ∀ z, η i z ≠ 0 → z ∈ A) (z : ℍ) (hz : z ∈ A) :
    literalOrbitBumpMass {i} η s (OrbitSurface.projection (sourceGroup s) z) = (η i z)^2 := by
  classical
  let : IsCancelSMul (sourceGroup s) ℍ := literalNormalSourceFamily.free s
  rw [literalOrbitBumpMass_projection]
  unfold literalCompactBumpMass
  simp only [Finset.sum_singleton]
  rw [tsum_eq_single (1 : FreeGroup Bool)]
  · simp only [wordMatrix,map_one,one_smul]
  · intro g hg
    have h0 : η i (wordMatrix (s : ℝ) g • z) = 0 := by
      by_contra h
      let a := originalWordEquiv s g
      have hProj : OrbitSurface.projection (sourceGroup s) z =
          OrbitSurface.projection (sourceGroup s) (wordMatrix (s : ℝ) g • z) :=
        (OrbitSurface.projection_eq_iff (sourceGroup s) _ _).mpr ⟨a,rfl⟩
      have hFix : a • z = z := (hA hz (hSupp _ h) hProj).symm
      have hOne := IsCancelSMul.eq_one_of_smul hFix
      exact hg ((originalWordEquiv s).injective (hOne.trans ((originalWordEquiv s).map_one).symm))
    simp only [h0,zero_pow (by decide : (2 : ℕ) ≠ 0)]

private theorem literalOrbitSingleBump_off {I : Type*} (η : I → ℍ → ℝ) (i : I)
    (s : ℝ≥0) (A : Set ℍ) (hSupp : ∀ z, η i z ≠ 0 → z ∈ A)
    (q : OrbitSurface (sourceGroup s)) (hq : q ∉ OrbitSurface.projection (sourceGroup s) '' A) :
    literalOrbitBumpMass {i} η s q = 0 := by
  classical
  obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective (sourceGroup s) q
  rw [literalOrbitBumpMass_projection]
  unfold literalCompactBumpMass
  simp only [Finset.sum_singleton]
  trans ∑' _g : FreeGroup Bool, (0 : ℝ)
  swap
  · exact tsum_zero
  apply tsum_congr
  intro g
  have h0 : η i (wordMatrix (s : ℝ) g • z) = 0 := by
    by_contra hg
    apply hq
    exact ⟨_,hSupp _ hg,OrbitSurface.projection_smul (sourceGroup s) (originalWordEquiv s g) z⟩
  simp [h0]

/-- The η⁴ contribution of each genuine physical chart descends to
one continuous compactly supported quotient localizer, and the sum is
the actual squared core cutoff at every original quotient point. -/
theorem exists_actual_compact_fourth_power_localizers {I : Type*}
    (T : Set ℝ≥0) (J : Finset I) (η : I → ℍ → ℝ) (K L : Set ℍ)
    (hK : IsCompact K) (hL : IsCompact L) (hKL : K ⊆ L)
    (hη : ∀ i ∈ J, Continuous (η i))
    (hSupp : ∀ i ∈ J, ∀ z, η i z ≠ 0 → z ∈ L)
    (hPos : ∀ z ∈ K, ∃ i ∈ J, 0 < η i z)
    (A : I → Set ℍ) (hA : ∀ i ∈ J, ∀ s : T, InjOn (OrbitSurface.projection (sourceGroup s)) (A i))
    (hASupp : ∀ i ∈ J, ∀ z, η i z ≠ 0 → z ∈ A i)
    (θ : ∀ s : T, OrbitSurface (sourceGroup s) → ℝ) (hθ : ∀ s : T, Continuous (θ s))
    (hLift : ∀ s : T, ∀ q, θ s q ≠ 0 → q ∈ OrbitSurface.projection (sourceGroup s) '' K) :
    ∃ ε > (0 : ℝ), let η₂ (i : I) (z : ℍ) := (η i z)^2
      ∃ G : I → ∀ s : T, OrbitSurface (sourceGroup s) → ℂ,
        (∀ i ∈ J, ∀ s : T, Continuous (G i s) ∧ HasCompactSupport (G i s)) ∧
        (∀ i ∈ J, ∀ s : T, ∀ q ∉ OrbitSurface.projection (sourceGroup s) '' A i, G i s q = 0) ∧
        (∀ i ∈ J, ∀ s : T, ∀ z ∈ A i,
          G i s (OrbitSurface.projection (sourceGroup s) z) =
            (((η i z)^4 * ((θ s (OrbitSurface.projection (sourceGroup s) z))^2 /
              max ε (literalCompactBumpMass J η₂ s z))) : ℝ)) ∧
        ∀ (s : T) q, (∑ i ∈ J, G i s q) = ((θ s q ^ 2 : ℝ) : ℂ) := by
  classical
  let η₂ (i : I) (z : ℍ) := (η i z)^2
  have hη₂ (i : I) (hi : i ∈ J) : Continuous (η₂ i) := (hη i hi).pow 2
  have hSupp₂ (i : I) (hi : i ∈ J) (z : ℍ) (hz : η₂ i z ≠ 0) : z ∈ L :=
    hSupp i hi z (fun h => hz (by simp [η₂,h]))
  obtain ⟨ε,hε,hOne,_,_,_⟩ := exists_literal_compact_bump_normalization J η₂ K L hK hL hKL hη₂ hSupp₂
    (fun z hz => by obtain ⟨i,hi,h⟩ := hPos z hz; exact ⟨i,hi,sq_pos_of_pos h⟩)
  let G (i : I) (s : T) (q : OrbitSurface (sourceGroup s)) : ℂ :=
    (((θ s q)^2 * literalOrbitBumpMass {i} η₂ s q /
      max ε (literalOrbitBumpMass J η₂ s q)) : ℝ)
  have hDen (s : T) : Continuous (fun q => max ε (literalOrbitBumpMass J η₂ s q)) :=
    continuous_const.max (literalOrbitBumpMass_continuous J η₂ L hL hη₂ hSupp₂ s)
  have hSame (s : T) (z : ℍ) (hz : z ∈ K) :
      ∑ i ∈ J, literalOrbitBumpMass {i} η₂ s (OrbitSurface.projection (sourceGroup s) z) =
        literalCompactBumpMass J η₂ s z := by
    let W : Set (FreeGroup Bool) := {g | ∃ w ≥ 2, ∃ y ∈ L, sourceHom w g • y ∈ L}
    have hW : W.Finite := normalized_pair_finite_compact_movers_at_endpoint L hL
    let U := hW.toFinset
    have hS (i : I) (hi : i ∈ J) : Summable
        (fun g : FreeGroup Bool => (η₂ i (wordMatrix (s : ℝ) g • z))^2) := by
      apply summable_of_ne_finset_zero (s := U)
      intro g hg
      have h0 : η₂ i (wordMatrix (s : ℝ) g • z) = 0 := by
        by_contra h
        exact hg (hW.mem_toFinset.mpr ⟨sourceParameter s,sourceParameter_le s,z,hKL hz,hSupp₂ i hi _ h⟩)
      simp [h0]
    simp only [literalOrbitBumpMass_projection,literalCompactBumpMass,Finset.sum_singleton]
    exact (Summable.tsum_finsetSum hS).symm
  refine ⟨ε,hε,G,?_,?_,?_,?_⟩
  · intro i hi s
    let : DiscreteTopology (sourceGroup s) := literalNormalSourceFamily.discrete s
    let : T2Space (OrbitSurface (sourceGroup s)) :=
      inferInstanceAs (T2Space (MulAction.orbitRel.Quotient (sourceGroup s) ℍ))
    have hM := literalOrbitBumpMass_continuous {i} η₂ L hL
      (fun j hj => by rw [Finset.mem_singleton.mp hj]; exact hη₂ i hi)
      (fun j hj => by rw [Finset.mem_singleton.mp hj]; exact hSupp₂ i hi) s
    have hC : Continuous (G i s) := Complex.continuous_ofReal.comp
      (((hθ s).pow 2).mul hM |>.div (hDen s) (fun q => (hε.trans_le (le_max_left _ _)).ne'))
    refine ⟨hC,?_⟩
    have hSupport : tsupport (G i s) ⊆ OrbitSurface.projection (sourceGroup s) '' L := by
      apply closure_minimal _ ((hL.image (OrbitSurface.continuous_projection (sourceGroup s))).isClosed)
      intro q hq
      by_contra hn
      have ht := literalOrbitSingleBump_off η₂ i s L (hSupp₂ i hi) q hn
      exact hq (by simp [G,ht])
    exact (hL.image (OrbitSurface.continuous_projection (sourceGroup s))).of_isClosed_subset isClosed_closure hSupport
  · intro i hi s q hq
    have h := literalOrbitSingleBump_off η₂ i s (A i)
      (fun z hz => hASupp i hi z (fun h => hz (by simp [η₂,h]))) q hq
    simp [G,h]
  · intro i hi s z hz
    have h := literalOrbitSingleBump_chart η₂ i s (A i) (hA i hi s)
      (fun x hx => hASupp i hi x (fun h => hx (by simp [η₂,h]))) z hz
    simp only [G,h,literalOrbitBumpMass_projection,η₂]
    push_cast
    ring
  · intro s q
    by_cases hn : θ s q = 0
    · simp [G,hn]
    obtain ⟨z,hz,rfl⟩ := hLift s q hn
    have hD : ε ≤ literalCompactBumpMass J η₂ s z := by
      by_contra! h
      have hTotal := hOne s z hz
      simp only [literalNormalizedCompactBump,literal_compact_bump_mass_deck_invariant,
        max_eq_left h.le] at hTotal
      simp_rw [← Finset.sum_div] at hTotal
      rw [tsum_div_const] at hTotal
      have hEq : literalCompactBumpMass J η₂ s z / ε = 1 := hTotal
      have hContra := (div_lt_one hε).mpr h
      rw [hEq] at hContra
      exact lt_irrefl _ hContra
    simp only [G,← Complex.ofReal_sum,Complex.ofReal_inj,literalOrbitBumpMass_projection,max_eq_right hD]
    rw [← Finset.sum_div,← Finset.mul_sum]
    change θ s _ ^ 2 * (∑ i ∈ J, literalOrbitBumpMass {i} η₂ s
      (OrbitSurface.projection (sourceGroup s) z)) / literalCompactBumpMass J η₂ s z = _
    rw [hSame s z hz]
    exact mul_div_cancel_right₀ _ (hε.trans_le hD).ne'

end WP.V5.Spectral.SchulzeExact
