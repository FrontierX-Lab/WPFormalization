import Papers.WP.Proof.Spectral.EisensteinConstantTerm.MeromorphicLeadingVector

/-! A graph pole at a real energy is excluded by orthogonality of the
holomorphic forcing to each possible leading graph eigenvector. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open Filter Set InnerProductSpace
open scoped _root_.Topology InnerProductSpace ComplexConjugate

private theorem spectral_parameter_distinct_eventually (s₀ : ℂ) :
    ∀ᶠ s in 𝓝[≠] s₀, s * (1 - s) ≠ s₀ * (1 - s₀) := by
  have hreflect : ∀ᶠ s in 𝓝[≠] s₀, s ≠ 1 - s₀ := by
    by_cases heq : 1 - s₀ = s₀
    · filter_upwards [self_mem_nhdsWithin] with z hz
      simpa only [heq, mem_compl_iff, mem_singleton_iff] using hz
    · exact nhdsWithin_le_nhds
        (isOpen_compl_singleton.mem_nhds (show s₀ ≠ 1 - s₀ from Ne.symm heq))
  filter_upwards [hreflect, self_mem_nhdsWithin] with s hs hne
  intro heq
  have hmul : (s - s₀) * (1 - s₀ - s) = 0 := by linear_combination heq
  rcases mul_eq_zero.mp hmul with h | h
  · exact hne (sub_eq_zero.mp h)
  · exact hs (sub_eq_zero.mp h).symm

set_option maxHeartbeats 4400000 in
-- The leading vector lives in a product of closed graph and normed-space submodules.
/-- A real-energy graph pole has a leading eigenvector in the specified closed
submodule. If all those eigenvectors annihilate the forcing, the pole is removable. -/
theorem original_meromorphic_graph_analytic_of_orthogonal_force
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (A : Submodule ℂ (V × V)) (hA : IsClosed (A : Set (V × V)))
    (hSym : ∀ x y : V × V, x ∈ A → y ∈ A → ⟪x.1, y.2⟫_ℂ = ⟪x.2, y.1⟫_ℂ)
    (K : Submodule ℂ V) (hK : IsClosed (K : Set V))
    (s₀ : ℂ) (hReal : conj (s₀ * (1 - s₀)) = s₀ * (1 - s₀))
    (P : ℂ → V × V) (hP : MeromorphicAt P s₀)
    (F : ℂ → V) (hF : AnalyticAt ℂ F s₀)
    (hGraph : ∀ᶠ s in 𝓝[≠] s₀, P s ∈ A)
    (hZero : ∀ᶠ s in 𝓝[≠] s₀, (P s).1 ∈ K)
    (hEq : ∀ᶠ s in 𝓝[≠] s₀, (P s).2 = (s * (1 - s)) • (P s).1 - F s)
    (hOrthog : ∀ u : V, u ∈ K → (u, (s₀ * (1 - s₀)) • u) ∈ A →
      ∀ᶠ s in 𝓝[≠] s₀, ⟪u, F s⟫_ℂ = 0) :
    ∃ G : ℂ → V × V, AnalyticAt ℂ G s₀ ∧ P =ᶠ[𝓝[≠] s₀] G := by
  rcases meromorphicAt_original_analytic_or_leading hP with h | ⟨n,G,hn,hG,hNe,hLead⟩
  · exact h
  exfalso
  have hA₀ : G s₀ ∈ A := by
    apply hA.mem_of_tendsto (b := 𝓝[≠] s₀) hG.continuousAt.continuousWithinAt
    filter_upwards [hLead,hGraph] with s he hg
    rw [←he]
    exact A.smul_mem _ hg
  have hG₁ : ContinuousAt (fun s => (G s).1) s₀ :=
    continuous_fst.continuousAt.comp hG.continuousAt
  have hG₂ : ContinuousAt (fun s => (G s).2) s₀ :=
    continuous_snd.continuousAt.comp hG.continuousAt
  let x := (G s₀).1
  let e₀ := s₀ * (1 - s₀)
  have hxK : x ∈ K := by
    apply hK.mem_of_tendsto (b := 𝓝[≠] s₀) hG₁.continuousWithinAt
    filter_upwards [hLead,hZero] with s he hk
    rw [← congrArg Prod.fst he]
    exact K.smul_mem _ hk
  let rhs (s : ℂ) := (s * (1 - s)) • (G s).1 - (s - s₀)^n • F s
  have hRhs : ContinuousAt rhs s₀ :=
    ((continuousAt_id.mul (continuousAt_const.sub continuousAt_id)).smul hG₁).sub
      (((continuousAt_id.sub continuousAt_const).pow n).smul hF.continuousAt)
  have hRhsEq : (fun s => (G s).2) =ᶠ[𝓝[≠] s₀] rhs := by
    filter_upwards [hLead,hEq] with s he hF'
    have h₁ : (G s).1 = (s - s₀)^n • (P s).1 := (congrArg Prod.fst he).symm
    have h₂ : (G s).2 = (s - s₀)^n • (P s).2 := (congrArg Prod.snd he).symm
    change (G s).2 = (s * (1 - s)) • (G s).1 - (s - s₀)^n • F s
    rw [h₁,h₂,hF',smul_sub,smul_comm ((s - s₀)^n) (s * (1 - s))]
  have hGraphEig : (G s₀).2 = e₀ • x := by
    have h := tendsto_nhds_unique_of_eventuallyEq hG₂.continuousWithinAt
      hRhs.continuousWithinAt hRhsEq
    simpa [rhs, e₀, x, zero_pow hn.ne'] using h
  have hxGraph : (x,e₀ • x) ∈ A := by
    rw [← hGraphEig]
    exact hA₀
  have hPair : (fun s => ⟪x,(G s).1⟫_ℂ) =ᶠ[𝓝[≠] s₀] 0 := by
    filter_upwards [hLead,hGraph,hEq,hOrthog x hxK hxGraph,
      spectral_parameter_distinct_eventually s₀] with s hL hPg hPeq hFzero hne
    have hS := hSym (x,e₀ • x) (P s) hxGraph hPg
    change ⟪x,(P s).2⟫_ℂ = ⟪e₀ • x,(P s).1⟫_ℂ at hS
    rw [hPeq,inner_sub_right,inner_smul_right,inner_smul_left,hFzero,sub_zero] at hS
    have hE : conj e₀ = e₀ := hReal
    rw [hE] at hS
    have hMul : (s * (1 - s) - e₀) * ⟪x,(P s).1⟫_ℂ = 0 := by
      rw [sub_mul,sub_eq_zero]
      exact hS
    have hOut := (mul_eq_zero.mp hMul).resolve_left (sub_ne_zero.mpr hne)
    rw [← congrArg Prod.fst hL]
    change ⟪x,(s - s₀)^n • (P s).1⟫_ℂ = 0
    rw [inner_smul_right,hOut,mul_zero]
  have hC : ContinuousAt (fun s => ⟪x,(G s).1⟫_ℂ) s₀ :=
    continuousAt_const.inner hG₁
  have hx₀ : x = 0 := by
    have h := tendsto_nhds_unique_of_eventuallyEq hC.continuousWithinAt
      (tendsto_const_nhds (x := (0 : ℂ))) hPair
    exact inner_self_eq_zero.mp h
  apply hNe
  exact Prod.ext hx₀ (by rw [hGraphEig,hx₀,smul_zero]; rfl)

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
