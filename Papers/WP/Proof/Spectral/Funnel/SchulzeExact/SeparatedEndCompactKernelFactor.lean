import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ReferenceDefectAdjointForm

/-! The nested-end difference factors through the original resolvent
between the two compact physical transition bands. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open InnerProductSpace ContinuousLinearMap
open scoped ComplexConjugate

namespace WP.V5.Spectral.SchulzeExact

variable {H E X Y : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

omit [CompleteSpace H] in
/-- The genuine resolvent is the product of the reference inverse and
its bounded shift correction in either order. -/
theorem reference_inverse_comp_shift (A : H →ₗ.[ℂ] H) (ξ β : ℂ)
    (R₀ R : H →L[ℂ] H)
    (hR₀ : ∀ f : H, ∃ hf : R₀ f ∈ A.domain, A ⟨R₀ f,hf⟩ - ξ • R₀ f = f)
    (hR : ∀ f : H, ∃ hf : R f ∈ A.domain, A ⟨R f,hf⟩ - β • R f = f)
    (hL₀ : ∀ u : A.domain, R₀ (A u - ξ • (u : H)) = (u : H))
    (hL : ∀ u : A.domain, R (A u - β • (u : H)) = (u : H)) :
    let L := ContinuousLinearMap.id ℂ H + (β - ξ) • R
    R₀.comp L = R ∧ L.comp R₀ = R := by
  dsimp only
  constructor
  · apply ContinuousLinearMap.ext
    intro f
    obtain ⟨hf,hEq⟩ := hR f
    let u : A.domain := ⟨R f,hf⟩
    have h := hL₀ u
    change R₀ (A u - ξ • R f) = R f at h
    have hArg : A u - ξ • R f = f + (β - ξ) • R f := by
      rw [show A u = f + β • R f from sub_eq_iff_eq_add.mp hEq, sub_smul]
      abel
    rw [hArg] at h
    exact h
  · apply ContinuousLinearMap.ext
    intro f
    obtain ⟨hf,hEq⟩ := hR₀ f
    let u : A.domain := ⟨R₀ f,hf⟩
    have h := hL u
    change R (A u - β • R₀ f) = R₀ f at h
    have hArg : A u - β • R₀ f = f - (β - ξ) • R₀ f := by
      rw [show A u = f + ξ • R₀ f from sub_eq_iff_eq_add.mp hEq, sub_smul]
      abel
    rw [hArg, map_sub, map_smul, sub_eq_iff_eq_add] at h
    change R₀ f + (β - ξ) • R (R₀ f) = R f
    exact h.symm

/-- On the original symmetric graph the resolvents at the two conjugate
spectral parameters are adjoints. -/
theorem formal_adjoint_reference_resolvents (A : H →ₗ.[ℂ] H) (β : ℂ)
    (hA : A.IsFormalAdjoint A) (R S : H →L[ℂ] H)
    (hR : ∀ f : H, ∃ hf : R f ∈ A.domain, A ⟨R f,hf⟩ - β • R f = f)
    (hS : ∀ f : H, ∃ hf : S f ∈ A.domain, A ⟨S f,hf⟩ - conj β • S f = f) :
    R.adjoint = S := by
  apply ContinuousLinearMap.ext
  intro g
  apply ext_inner_left ℂ
  intro f
  let u : A.domain := ⟨R f,(hR f).choose⟩
  let v : A.domain := ⟨S g,(hS g).choose⟩
  calc
    _ = inner ℂ (R f) g := R.adjoint_inner_right f g
    _ = inner ℂ (R f) (A v - conj β • S g) := by rw [(hS g).choose_spec]
    _ = inner ℂ (A u - β • R f) (S g) := by
      simp only [inner_sub_right, inner_sub_left, inner_smul_right, inner_smul_left]
      rw [show inner ℂ (R f) (A v) = inner ℂ (A u) (S g) from (hA u v).symm]
    _ = _ := by rw [(hR f).choose_spec]

/-- The adjoint of the forward differential defect equals the
oppositely oriented reverse defect with the true reference inverse. -/
theorem reference_defect_inverse_adjoint
    (A : H →ₗ.[ℂ] H) (B : E →ₗ.[ℂ] E) (ξ : ℂ)
    (hA : A.IsFormalAdjoint A) (hB : B.IsFormalAdjoint B)
    (R : H →L[ℂ] H) (S : E →L[ℂ] E) (hR : R.adjoint = R)
    (hRA : ∀ f : H, ∃ hf : R f ∈ A.domain, A ⟨R f,hf⟩ - ξ • R f = f)
    (hSB : ∀ g : E, ∃ hg : S g ∈ B.domain, B ⟨S g,hg⟩ - ξ • S g = g)
    (U D : H →L[ℂ] E) (C : E →L[ℂ] H)
    (hD : ∀ u : A.domain, ∃ h : U (u : H) ∈ B.domain,
      B ⟨U (u : H),h⟩ = U (A u) + D (A u - ξ • (u : H)))
    (hC : ∀ v : B.domain, ∃ h : U.adjoint (v : E) ∈ A.domain,
      A ⟨U.adjoint (v : E),h⟩ = U.adjoint (B v) + C (B v - ξ • (v : E))) :
    R.comp C = -(S.adjoint.comp D).adjoint := by
  apply ContinuousLinearMap.ext
  intro g
  apply ext_inner_left ℂ
  intro f
  let u : A.domain := ⟨R f,(hRA f).choose⟩
  let v : B.domain := ⟨S g,(hSB g).choose⟩
  have h := reference_cutoff_reverse_defect_adjoint_form A B ξ hA hB U D C hD hC u v
  change inner ℂ (R f) (C (B v - ξ • S g)) = -(inner ℂ (D (A u - ξ • R f)) (S g)) at h
  rw [show B v - ξ • S g = g from (hSB g).choose_spec,
    show A u - ξ • R f = f from (hRA f).choose_spec] at h
  simp only [neg_apply, comp_apply, inner_neg_right]
  calc
    _ = inner ℂ (R.adjoint f) (C g) := (R.adjoint_inner_left (C g) f).symm
    _ = inner ℂ (R f) (C g) := by rw [hR]
    _ = -(inner ℂ (D f) (S g)) := h
    _ = -(inner ℂ (S.adjoint (D f)) g) := by rw [S.adjoint_inner_left]
    _ = _ := by rw [adjoint_inner_right, comp_apply]

omit [CompleteSpace H] [CompleteSpace E] [CompleteSpace X] in
/-- A separated derivative kernel identified on the original compact
graph tests determines the full bounded reference defect factor. -/
theorem reference_defect_kernel_factor_of_compact_graph
    (A : H →ₗ.[ℂ] H) (core : Submodule ℂ (H × H))
    (hCore : (A.graph : Set (H × H)) = closure (core : Set (H × H)))
    (ξ : ℂ) (R : H →L[ℂ] H) (J S : E →L[ℂ] E) (D : H →L[ℂ] E)
    (V : H →L[ℂ] X) (K : X →L[ℂ] E)
    (hR : ∀ f : H, ∃ hf : R f ∈ A.domain, A ⟨R f,hf⟩ - ξ • R f = f)
    (hTest : ∀ p ∈ core, J (S (D (p.2 - ξ • p.1))) = K (V p.1)) :
    J.comp (S.comp D) = K.comp (V.comp R) := by
  let F (p : H × H) := J (S (D (p.2 - ξ • p.1)))
  let G (p : H × H) := K (V p.1)
  have hF : Continuous F := J.continuous.comp (S.continuous.comp
    (D.continuous.comp (continuous_snd.sub (continuous_const.smul continuous_fst))))
  have hG : Continuous G := K.continuous.comp (V.continuous.comp continuous_fst)
  have hEq : closure (core : Set (H × H)) ⊆ {p | F p = G p} :=
    closure_minimal hTest (isClosed_eq hF hG)
  apply ContinuousLinearMap.ext
  intro f
  obtain ⟨hf,hfEq⟩ := hR f
  let u : A.domain := ⟨R f,hf⟩
  have hp : ((u : H),A u) ∈ closure (core : Set (H × H)) := hCore ▸ A.mem_graph u
  have h := hEq hp
  change J (S (D (A u - ξ • R f))) = K (V (R f)) at h
  rw [show A u - ξ • R f = f from hfEq] at h
  exact h

omit [CompleteSpace X] in
/-- The true nested cutoff identity has the original spectral resolvent
in its compact middle. Both end factors are kernels on fixed transition
bands, with the conjugated spectral parameter in the right factor. -/
theorem separated_relative_resolvent_compact_kernel_factor
    (J S Sbar N : E →L[ℂ] E) (R₀ L R : H →L[ℂ] H)
    (D D' : H →L[ℂ] E) (C : E →L[ℂ] H)
    (V : H →L[ℂ] X) (W : H →L[ℂ] Y) (K : X →L[ℂ] E) (K' : Y →L[ℂ] E)
    (hJ : J.adjoint = J) (hR₀ : R₀.adjoint = R₀)
    (hSN : ∃ S₀ : E →L[ℂ] E, R₀.comp C = -(S₀.adjoint.comp D').adjoint ∧
      Sbar.adjoint = S₀.comp N)
    (hL : R₀.comp L = L.comp R₀) (hR : L.comp R₀ = R)
    (hK : J.comp (S.comp D) = K.comp (V.comp R₀))
    (hK' : J.comp (Sbar.comp D') = K'.comp (W.comp R₀)) :
    -(J.comp (S.comp (D.comp (L.comp (C.comp (N.comp J)))))) =
      K.comp (V.comp (R.comp (W.adjoint.comp K'.adjoint))) := by
  obtain ⟨S₀,hD',hN⟩ := hSN
  have hReverse : R₀.comp (C.comp (N.comp J)) =
      -(R₀.comp (W.adjoint.comp K'.adjoint)) := by
    have hAdj : (S₀.adjoint.comp D').adjoint.comp (N.comp J) =
        (J.comp (Sbar.comp D')).adjoint := by
      simp only [adjoint_comp, adjoint_adjoint, hJ, hN, comp_assoc]
    calc
      _ = -((S₀.adjoint.comp D').adjoint.comp (N.comp J)) := by
        rw [← comp_assoc, hD', neg_comp]
      _ = -((J.comp (Sbar.comp D')).adjoint) := congrArg Neg.neg hAdj
      _ = _ := by rw [hK']; simp only [adjoint_comp, hR₀, comp_assoc]
  calc
    _ = -((J.comp (S.comp D)).comp (L.comp (C.comp (N.comp J)))) := by
      simp only [comp_assoc]
    _ = -(K.comp (V.comp (R₀.comp (L.comp (C.comp (N.comp J)))))) := by
      rw [hK]; simp only [comp_assoc]
    _ = -(K.comp (V.comp (L.comp (R₀.comp (C.comp (N.comp J)))))) := by
      rw [← comp_assoc R₀ L, hL, comp_assoc]
    _ = K.comp (V.comp ((L.comp R₀).comp (W.adjoint.comp K'.adjoint))) := by
      rw [hReverse]
      simp only [comp_neg, neg_neg, comp_assoc]
    _ = _ := by rw [hR]

end WP.V5.Spectral.SchulzeExact
