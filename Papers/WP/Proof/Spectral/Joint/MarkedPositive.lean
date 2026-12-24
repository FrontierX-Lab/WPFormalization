import Papers.WP.Proof.Spectral.Joint.SpectralFamily

/-! Removing the zero eigenspace on every finite-area quotient, including compact ones. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Task2.CriticalMoving.ActualOperator
open Set MeasureTheory InnerProductSpace
open scoped UpperHalfPlane MatrixGroups ENNReal
open PartialSpectral

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable [IsFiniteMeasure (ActualPDE.surfaceArea Γ)]

/-- No cap at a quarter is introduced for closed quotients. -/
theorem mean_zero_spectrum_positive (hC : GraphSingleValued (closedDifferentialGraph Γ)) :
    realSpectrum (part (laplacian Γ hC) (meanZero Γ)) =
      realSpectrum (laplacian Γ hC) ∩ Ioi 0 := by
  open WP.V5.Stage1.CriticalComplement WP.V5.Spectral.FunnelSmallSpectrumProof in
  let A := laplacian Γ hC
  let K := constants Γ
  let V := meanZero Γ
  let B := part A V
  let _ : FiniteDimensional ℂ K := FiniteDimensional.span_of_finite ℂ (finite_singleton _)
  have hK (k : K) : ∃ hk : (k : H Γ) ∈ A.domain, A ⟨k, hk⟩ = 0 := by
    have hm : (k : H Γ) ∈ eigenspace A 0 := (zero_eigenspace_eq_constants Γ hC) ▸ k.property
    obtain ⟨hd, he⟩ := (mem_eigenspace_iff A 0 k).mp hm
    exact ⟨hd, by simpa only [Complex.ofReal_zero, zero_smul] using he⟩
  have hV (x : A.domain) : A x ∈ V := by
    refine (K.mem_orthogonal _).mpr ?_
    intro k hk
    obtain ⟨hd, hz⟩ := hK ⟨k, hk⟩
    have he := laplacian_formal_adjoint_of_compact_core Γ hC ⟨k, hd⟩ x
    rw [hz, inner_zero_left] at he
    exact he.symm
  let kpart (x : A.domain) : A.domain := by
    let k := K.orthogonalProjectionOnto (x : H Γ)
    exact ⟨k, (hK k).choose⟩
  have hkpart (x : A.domain) : A (kpart x) = 0 :=
    (hK (K.orthogonalProjectionOnto (x : H Γ))).choose_spec
  have hPV (x : A.domain) : V.starProjection x = ((x - kpart x : A.domain) : H Γ) :=
    K.starProjection_orthogonal_val x.val
  have hdV (x : A.domain) : V.starProjection x ∈ A.domain :=
    hPV x ▸ (x - kpart x).property
  have hComm (x : A.domain) : A ⟨V.starProjection x, hdV x⟩ = V.starProjection (A x) := by
    rw [V.starProjection_eq_self_iff.mpr (hV x)]
    rw [show (⟨V.starProjection x, hdV x⟩ : A.domain) = x - kpart x from Subtype.ext (hPV x)]
    change A.toFun (x - kpart x) = A.toFun x
    rw [map_sub]
    change A x - A (kpart x) = A x
    rw [hkpart, sub_zero]
  have hSubset : realSpectrum B ⊆ realSpectrum A := reducing_realSpectrum_subset A V hdV hComm
  have hLift (lam : ℝ) (hN : lam ≠ 0) (hlam : lam ∈ realSpectrum A) : lam ∈ realSpectrum B := by
    intro hn
    exact hlam (kernel_complement_resolvent_extend A K hK hV (Complex.ofReal_ne_zero.mpr hN) hn)
  have hNonneg := WP.V5.Spectral.OperatorFormCore.nonnegative_selfAdjoint_realSpectrum_subset A
    (laplacian_selfAdjoint Γ hC) (laplacian_isClosed Γ hC) (laplacian_nonnegative Γ hC)
  have hNonnegB : realSpectrum B ⊆ Ici 0 := hSubset.trans hNonneg
  have hIsolated (hz : (0 : ℝ) ∈ realSpectrum A) : ∃ ε : ℝ, 0 < ε ∧
      realSpectrum A ∩ Ioo (-ε) ε = {0} := by
    have hNotEss : (0 : ℝ) ∉ essentialRealSpectrum A := by
      intro hz'
      have : (1 / 4 : ℝ) ≤ 0 := actual_essentialRealSpectrum_subset_quarter_ray Γ hC hz'
      norm_num at this
    have hIso : IsIsolatedFiniteMultiplicityEigenvalue A 0 := by
      by_contra h
      exact hNotEss ⟨hz, h⟩
    obtain ⟨_, _, ε, hε, hEq⟩ := hIso
    exact ⟨ε, hε, by simpa only [zero_sub, zero_add] using hEq⟩
  have hZero : (0 : ℝ) ∉ realSpectrum B := by
    intro hz
    obtain ⟨ε, hε, hEq⟩ := hIsolated (hSubset hz)
    have hIsoB : realSpectrum B ∩ Ioo (0 - ε) (0 + ε) = {0} := by
      simp only [zero_sub, zero_add]
      refine Subset.antisymm ?_ ?_
      · intro x hx
        exact hEq.le ⟨hSubset hx.1, hx.2⟩
      · intro x hx
        have hxz := mem_singleton_iff.mp hx
        subst x
        exact ⟨hz, ⟨neg_lt_zero.mpr hε, hε⟩⟩
    let : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
    let : TopologicalSpace.SeparableSpace V := by infer_instance
    have hEigenB := WP.V5.Spectral.IsolatedSpectralPointClassical.isolated_spectral_point_eigenvalue
      V B (meanZero_part_selfAdjoint Γ hC) 0 hz ⟨ε, hε, hIsoB⟩
    apply hEigenB
    apply bot_unique
    intro u hu
    obtain ⟨hd, hEig⟩ := (mem_eigenspace_iff B 0 u).mp hu
    have hCoe := part_apply_coe A V ⟨u, hd⟩
    have hAu : (u : H Γ) ∈ eigenspace A 0 := by
      refine (mem_eigenspace_iff A 0 u).mpr ⟨part_domain_mem_ambient A V ⟨u, hd⟩, ?_⟩
      rw [←hCoe, hEig]
      rfl
    have huK : (u : H Γ) ∈ K := by
      change (u : H Γ) ∈ eigenspace (laplacian Γ hC) 0 at hAu
      rwa [zero_eigenspace_eq_constants Γ hC] at hAu
    have hzu := inner_self_eq_zero.mp ((K.mem_orthogonal _).mp u.property _ huK)
    exact (Submodule.mem_bot ℂ).mpr (Subtype.ext hzu)
  have hPositive (x : ℝ) (hx : x ∈ realSpectrum B) : 0 < x :=
    lt_of_le_of_ne (hNonnegB hx) (fun h => hZero (h ▸ hx))
  exact Set.Subset.antisymm (fun x hx => ⟨hSubset hx, hPositive x hx⟩)
    (fun x hx => hLift x (ne_of_gt hx.2) hx.1)

end WP.V5.Task2.CriticalMoving.ActualOperator
