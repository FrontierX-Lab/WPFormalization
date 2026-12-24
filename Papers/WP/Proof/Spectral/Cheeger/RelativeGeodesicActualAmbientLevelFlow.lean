import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualAmbientLevelExtension
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicRegularLeafIntegralSmoothness

/-! The complete oriented ambient flow of the original compact regular cut level. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff UpperHalfPlane MatrixGroups Manifold

namespace WP.Spectral.RelativeGeodesic

open WP.Geometry.HyperbolicModel ConvexDomain
open WP.V5.Task2.CriticalMoving

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The original cut scalar extends near its compact regular level. Its
actual ambient tangent generates a smooth complete flow, is nonzero on the
original level, and preserves the extended scalar for every real time. -/
theorem exists_originalAmbientRegularLevelFlow
    (C : Set ℍ) (hInv : Invariant Γ C) (hClosure : closure (interior C) = C)
    (u : Space Γ C → ℝ) (φ : ℂ → ℝ) (r : ℝ)
    (hφ : ContDiffOn ℝ ∞ φ ActualPDE.upperHalfPlaneSet)
    (hRead : ∀ w : C, φ (w.val : ℂ) = u (restrictedProjection Γ C w))
    (hReg : RegularRelativeLevel C φ r) (hCompact : IsCompact {x : Space Γ C | u x = r}) :
    ∃ (F : OrbitSurface Γ → ℝ) (W : Set (OrbitSurface Γ))
      (V : (q : OrbitSurface Γ) → TangentSpace 𝓘(ℝ, ℂ) q)
      (A : AddAction ℝ (OrbitSurface Γ)),
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ F ∧ IsOpen W ∧
      (Subtype.val '' {x : Space Γ C | u x = r}) ⊆ W ∧
      (∀ x : Space Γ C, x.val ∈ W → F x = u x) ∧
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent ∞
        (fun q => (⟨q, V q⟩ : TangentBundle 𝓘(ℝ, ℂ) (OrbitSurface Γ))) ∧
      (∀ x : Space Γ C, u x = r → V x.val ≠ 0) ∧
      (∀ x : OrbitSurface Γ, IsMIntegralCurve (fun t : ℝ => A.vadd t x) V) ∧
      (∀ x : OrbitSurface Γ, ∀ t : ℝ, F (A.vadd t x) = F x) ∧
      (∀ z : C, OrbitSurface.projection Γ z.val ∈ W →
        fderiv ℝ (F ∘ originalComplexOrbitProjection Γ) (z.val : ℂ) =
          fderiv ℝ φ (z.val : ℂ)) := by
  obtain ⟨F, W, hF, hW, hKW, hFW, hD⟩ :=
    exists_originalAmbientLevelExtension Γ C hInv hClosure u φ r hφ hRead hCompact
  let K := Subtype.val '' {x : Space Γ C | u x = r}
  have hK : IsCompact K := hCompact.image continuous_subtype_val
  let : IsManifold 𝓘(ℝ, ℂ) ∞ (OrbitSurface Γ) := IsManifold.of_le (show ∞ ≤ ω from le_top)
  obtain ⟨S, hSC, hKS, _⟩ := exists_compact_between hK isOpen_univ (subset_univ K)
  have hSep : Disjoint (interior S)ᶜ K := by
    rw [disjoint_left]
    exact fun _ hx hy => hx (hKS hy)
  obtain ⟨b, hb0, hb1, _⟩ :=
    exists_contMDiffMap_zero_one_of_isClosed 𝓘(ℝ, ℂ) isOpen_interior.isClosed_compl
      hK.isClosed hSep (n := (⊤ : ℕ∞))
  let V (q : OrbitSurface Γ) := b q • originalOrbitLevelTangent Γ F q
  have hV : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent ∞
        (fun q => (⟨q, V q⟩ : TangentBundle 𝓘(ℝ, ℂ) (OrbitSurface Γ))) :=
    b.contMDiff.smul_section (originalOrbitLevelTangent_contMDiff Γ F hF)
  have hV0 : ∀ q ∉ S, V q = 0 := by
    intro q hq
    have h0 : b q = 0 := hb0 (fun hi => hq (interior_subset hi))
    simp only [V, h0, zero_smul]
  have hVT (q : OrbitSurface Γ) : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ) F q (V q) = 0 := by
    rw [show V q = b q • originalOrbitLevelTangent Γ F q from rfl,
      map_smul, originalOrbitLevelTangent_annihilates Γ F hF, smul_zero]
  obtain ⟨A, hA⟩ :=
    exists_addAction_of_compact_supported_manifold_field V (hV.of_le (by simp)) S hSC hV0
  refine ⟨F, W, V, A, hF, hW, hKW, hFW, hV, ?_, hA, ?_, hD⟩
  · intro x hx
    have hxK : x.val ∈ K := ⟨x, hx, rfl⟩
    have hb : b x.val = 1 := hb1 hxK
    obtain ⟨w, hw, hwx⟩ := x.property
    have hwW := hKW hxK
    have hL : restrictedProjection Γ C ⟨w, hw⟩ = x := Subtype.ext hwx
    have hwφ : φ (w : ℂ) = r := (hRead ⟨w, hw⟩).trans (hL.symm ▸ hx)
    have hNZ : fderiv ℝ (F ∘ originalComplexOrbitProjection Γ) (w : ℂ) ≠ 0 := by
      rw [hD ⟨w, hw⟩ (hwx.symm ▸ hwW)]
      exact hReg.1 w hw hwφ
    simp only [V, hb, one_smul]
    rw [← hwx]
    exact originalOrbitLevelTangent_ne_zero_at_lift Γ F hF w hNZ
  · intro x t
    have he := manifold_integral_curve_preserves_first_integral (hA x) F
      (hF.mdifferentiable (by simp)) hVT t
    have hz := A.zero_vadd x
    exact he.trans (congrArg F hz)

end WP.Spectral.RelativeGeodesic
