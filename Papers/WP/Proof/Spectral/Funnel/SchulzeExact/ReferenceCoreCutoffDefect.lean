import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ReferenceCutoffCommutator
import Mathlib.Analysis.Normed.Operator.Extend

/-! A genuine compact graph cutoff defect extends from the original graph
through its fixed reference inverse. -/

noncomputable section
set_option autoImplicit false

open Set

namespace WP.V5.Spectral.SchulzeExact

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The shifted compact graph of the original operator is dense. A
cutoff defect bounded on it extends uniquely, and the transported
pair satisfies the target's actual closed graph equation. -/
theorem exists_reference_cutoff_defect_of_compact_graph
    (A : H →ₗ.[ℂ] H) (B : K →ₗ.[ℂ] K) (core : Submodule ℂ (H × H))
    (hCore : (A.graph : Set (H × H)) = closure (core : Set (H × H))) (hB : B.IsClosed)
    (ξ : ℂ) (R₀ : H →L[ℂ] H) (T : H →L[ℂ] K)
    (hR₀ : ∀ f : H, ∃ h : R₀ f ∈ A.domain, A ⟨R₀ f,h⟩ - ξ • R₀ f = f)
    (c : core →ₗ[ℂ] K) (M : ℝ) (hM : 0 ≤ M)
    (hBound : ∀ p : core, ‖c p‖ ≤ M * ‖p.val.2 - ξ • p.val.1‖)
    (hTransfer : ∀ p : core, (T p.val.1, T p.val.2 + c p) ∈ B.graph) :
    ∃ D : H →L[ℂ] K, ‖D‖ ≤ M ∧
      (∀ p : core, D (p.val.2 - ξ • p.val.1) = c p) ∧
      ∀ f : H, ∃ h : T (R₀ f) ∈ B.domain,
        B ⟨T (R₀ f),h⟩ = T (A ⟨R₀ f,(hR₀ f).choose⟩) + D f := by
  let J : (H × H) →L[ℂ] H := ContinuousLinearMap.snd ℂ H H - ξ • ContinuousLinearMap.fst ℂ H H
  let j : core →ₗ[ℂ] H := J.toLinearMap.comp core.subtype
  have hDense : DenseRange j := by
    intro f
    let u : A.domain := ⟨R₀ f,(hR₀ f).choose⟩
    let p : H × H := (R₀ f,A u)
    have hp : p ∈ closure (core : Set (H × H)) := hCore ▸ (A.mem_graph u)
    have hq : J p ∈ closure (J '' (core : Set (H × H))) :=
      image_closure_subset_closure_image J.continuous ⟨p,hp,rfl⟩
    have hIm : J '' (core : Set (H × H)) = range j := by
      ext x
      constructor
      · rintro ⟨p,hp,rfl⟩
        exact ⟨⟨p,hp⟩,rfl⟩
      · rintro ⟨p,rfl⟩
        exact ⟨p.val,p.property,rfl⟩
    rw [hIm,show J p = f from (hR₀ f).choose_spec] at hq
    exact hq
  let D := c.extendOfNorm j
  have hBound' (p : core) : ‖c p‖ ≤ M * ‖j p‖ := hBound p
  have hMatch (p : core) : D (p.val.2 - ξ • p.val.1) = c p :=
    LinearMap.extendOfNorm_eq hDense ⟨M,hBound'⟩ p
  refine ⟨D,LinearMap.opNorm_extendOfNorm_le hDense hM hBound',hMatch,?_⟩
  intro f
  let u : A.domain := ⟨R₀ f,(hR₀ f).choose⟩
  let p : H × H := (R₀ f,A u)
  have hG : p ∈ A.graph := A.mem_graph u
  have hT := cutoff_closed_graph_of_compact_graph A B (core : Set (H × H)) hCore hB T (D.comp J)
    (fun q hq => by
      let q₀ : core := ⟨q,hq⟩
      have hEq : (D.comp J) q = c q₀ := hMatch q₀
      rw [hEq]
      exact hTransfer q₀) p hG
  have hEq : (D.comp J) p = D f := congrArg D (hR₀ f).choose_spec
  change (T (R₀ f),T (A u) + (D.comp J) p) ∈ B.graph at hT
  rw [hEq] at hT
  obtain ⟨v,hv,hval⟩ := B.mem_graph_iff.mp hT
  have hv' : v.val = T (R₀ f) := hv
  let hDom : T (R₀ f) ∈ B.domain := hv' ▸ v.property
  have hSame : (⟨T (R₀ f),hDom⟩ : B.domain) = v := Subtype.ext hv'.symm
  refine ⟨hDom,?_⟩
  rw [hSame]
  exact hval

/-- A pointwise domain and norm verification on the compact graph
suffices. Linearity of the defect comes from the two original operators. -/
theorem exists_reference_cutoff_defect_of_compact_graph_bound
    (A : H →ₗ.[ℂ] H) (B : K →ₗ.[ℂ] K) (core : Submodule ℂ (H × H))
    (hCore : (A.graph : Set (H × H)) = closure (core : Set (H × H))) (hB : B.IsClosed)
    (ξ : ℂ) (R₀ : H →L[ℂ] H) (T : H →L[ℂ] K)
    (hR₀ : ∀ f : H, ∃ h : R₀ f ∈ A.domain, A ⟨R₀ f,h⟩ - ξ • R₀ f = f)
    (M : ℝ) (hM : 0 ≤ M)
    (hBound : ∀ p : core, ∃ h : T p.val.1 ∈ B.domain,
      ‖B ⟨T p.val.1,h⟩ - T p.val.2‖ ≤ M * ‖p.val.2 - ξ • p.val.1‖) :
    ∃ D : H →L[ℂ] K, ‖D‖ ≤ M ∧
      (∀ p : core, D (p.val.2 - ξ • p.val.1) =
        B ⟨T p.val.1,(hBound p).choose⟩ - T p.val.2) ∧
      ∀ f : H, ∃ h : T (R₀ f) ∈ B.domain,
        B ⟨T (R₀ f),h⟩ = T (A ⟨R₀ f,(hR₀ f).choose⟩) + D f := by
  let Tb : core →ₗ[ℂ] K := T.toLinearMap.comp ((LinearMap.fst ℂ H H).comp core.subtype)
  let Ts : core →ₗ[ℂ] K := T.toLinearMap.comp ((LinearMap.snd ℂ H H).comp core.subtype)
  let V : core →ₗ[ℂ] B.domain := Tb.codRestrict B.domain (fun p => (hBound p).choose)
  let c := B.toFun.comp V - Ts
  have hMatch (p : core) : c p = B ⟨T p.val.1,(hBound p).choose⟩ - T p.val.2 := rfl
  have hTransfer (p : core) : (T p.val.1, T p.val.2 + c p) ∈ B.graph := by
    let w : B.domain := ⟨T p.val.1,(hBound p).choose⟩
    have hSum : T p.val.2 + (B w - T p.val.2) = B w := by abel
    rw [hMatch]
    change (T p.val.1,T p.val.2 + (B w - T p.val.2)) ∈ B.graph
    rw [hSum]
    exact B.mem_graph w
  exact exists_reference_cutoff_defect_of_compact_graph A B core hCore hB ξ R₀ T hR₀ c M hM
    (fun p => (hBound p).choose_spec) hTransfer

end WP.V5.Spectral.SchulzeExact
