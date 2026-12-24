import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualCyclicAreaCutoffReference
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualNestedGreenEndCutoffs
import Papers.WP.Proof.Geometry.ActualComplexCollarEnergy.ComplexCollarEnergy

/-! The selected original observer and its two distinct plateaus
produce the same exact nested smooth cutoffs on the complete model. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory
open scoped MatrixGroups UpperHalfPlane ContDiff Topology

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving WP.V5.Stage1.MarkedQuotientTransport

/-- An actual saturated end gives the original model quotient equality
and the genuine inclusion fibres. -/
theorem actual_cyclic_end_embedding_facts
    {H G : Subgroup SL(2, ℝ)} (hHG : H ≤ G) (V : Set ℍ)
    (hSat : ∀ (g : H) (x : ℍ), g • x ∈ V ↔ x ∈ V)
    (hFibre : ∀ x ∈ V, ∀ y ∈ V, OrbitSurface.projection G x = OrbitSurface.projection G y →
      ∃ g : H, g • x = y) :
    OrbitSurface.projection H ⁻¹' (OrbitSurface.projection H '' V) = V ∧
      ∀ x ∈ V, ∀ y ∈ V, OrbitSurface.projection G x = OrbitSurface.projection G y →
        OrbitSurface.projection H x = OrbitSurface.projection H y := by
  refine ⟨?_,fun x hx y hy h => (OrbitSurface.projection_eq_iff H x y).mpr (hFibre x hx y hy h)⟩
  ext x
  constructor
  · rintro ⟨y,hy,hxy⟩
    obtain ⟨g,hg⟩ := (OrbitSurface.projection_eq_iff H x y).mp hxy.symm
    exact (hSat g x).mp (hg ▸ hy)
  · intro hx
    exact mem_image_of_mem _ hx

/-- Exact subgroup fibres carry the original closed support to the world lift. -/
theorem actual_cyclic_world_support
    {H G : Subgroup SL(2, ℝ)} [IsCancelSMul G ℍ] (hHG : H ≤ G)
    (V : Set ℍ) (hV : IsOpen V) (hSat : ∀ (g : H) (x : ℍ), g • x ∈ V ↔ x ∈ V)
    (hFibre : ∀ x ∈ V, ∀ y ∈ V, OrbitSurface.projection G x = OrbitSurface.projection G y →
      ∃ g : H, g • x = y)
    (f : OrbitSurface G → ℝ) (hSupp : tsupport f ⊆ OrbitSurface.projection G '' V) :
    tsupport (actualGreenEndCutoffLift V f) ⊆ V := by
  let H' := H.subgroupOf G
  have hIso : ∀ g : H', ∃ u : H, (u : SL(2, ℝ)) = ((g : G) : SL(2, ℝ)) :=
    fun g => ⟨⟨(g : G).val,g.property⟩,rfl⟩
  apply actual_green_lift_tsupport_subset G H' V hV _ _ f hSupp
  · intro g x
    obtain ⟨u,hu⟩ := hIso g
    change (((g : G) : SL(2, ℝ)) • x) ∈ V ↔ x ∈ V
    rw [← hu]
    exact hSat u x
  · intro x hx y hy he
    obtain ⟨g,hg⟩ := hFibre x hx y hy he
    exact ⟨⟨⟨g.val,hHG g.property⟩,g.property⟩,hg⟩

set_option maxHeartbeats 1800000 in
-- Both radial compact transitions use the same actual model and original cutout.
/-- The original nested localizations give the exact two closed model
reference cutoffs, the continuous observer and the true plateau
identities in this same physically embedded cyclic end. -/
theorem actual_cyclic_model_nesting
    {H G : Subgroup SL(2, ℝ)} [DiscreteTopology H] [IsCancelSMul H ℍ]
    [DiscreteTopology G] [IsCancelSMul G ℍ]
    {p : ℝ × ℝ → ℍ} {U : Set ℝ} (P : ActualCyclicAreaData H p U) (hHG : H ≤ G)
    (V : Set ℍ) (hV : IsOpen V)
    (hSat : ∀ (g : H) (x : ℍ), g • x ∈ V ↔ x ∈ V)
    (hFibre : ∀ x ∈ V, ∀ y ∈ V, OrbitSurface.projection G x = OrbitSurface.projection G y →
      ∃ g : H, g • x = y)
    (J₀ κ₀ χ₀ : OrbitSurface G → ℝ)
    (hS₀ : ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift G (fun q => (J₀ q : ℂ)))
      ActualPDE.upperHalfPlaneSet)
    (hS₁ : ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift G (fun q => (κ₀ q : ℂ)))
      ActualPDE.upperHalfPlaneSet)
    (hS₂ : ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift G (fun q => (χ₀ q : ℂ)))
      ActualPDE.upperHalfPlaneSet)
    (hB₀ : ∀ q, |J₀ q| ≤ 1) (hB₁ : ∀ q, |κ₀ q| ≤ 1) (hB₂ : ∀ q, |χ₀ q| ≤ 1)
    (hs₀ : tsupport J₀ ⊆ OrbitSurface.projection G '' V)
    (hs₁ : tsupport κ₀ ⊆ OrbitSurface.projection G '' V)
    (hs₂ : tsupport χ₀ ⊆ OrbitSurface.projection G '' V)
    (hOne₁ : ∀ q ∈ tsupport J₀, κ₀ q = 1) (hOne₂ : ∀ q ∈ tsupport κ₀, χ₀ q = 1)
    (κ χ : ℝ → ℝ) (A₁ B₁ A₂ B₂ : ℝ) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (hL₁ : ∀ a ≤ A₁, κ a = 1) (hR₁ : ∀ a ≥ B₁, κ a = 0)
    (hL₂ : ∀ a ≤ A₂, χ a = 1) (hR₂ : ∀ a ≥ B₂, χ a = 0)
    (hRead₁ : ∀ x : ℝ × ℝ, x.1 ∈ U → actualGreenEndCutoffLift V κ₀ (p x) = κ x.1)
    (hRead₂ : ∀ x : ℝ × ℝ, x.1 ∈ U → actualGreenEndCutoffLift V χ₀ (p x) = χ x.1) :
    let J := actualCyclicCutoff H G hHG V J₀
    let K := actualCyclicCutoff H G hHG V κ₀
    let X := actualCyclicCutoff H G hHG V χ₀
    Continuous J ∧ (∀ q, |J q| ≤ 1) ∧
      ActualEndReferenceCutoff H G hHG V K ∧ ActualEndReferenceCutoff H G hHG V X ∧
      (∀ q ∈ tsupport (fun x => (K x : ℂ)), X q = 1) ∧
      ∀ q, X q * (K q * J q) = J q := by
  intro J K X
  obtain ⟨hSat',hFibre'⟩ := actual_cyclic_end_embedding_facts hHG V hSat hFibre
  have hW₀ := actual_cyclic_world_support hHG V hV hSat hFibre J₀ hs₀
  have hW₁ := actual_cyclic_world_support hHG V hV hSat hFibre κ₀ hs₁
  have hW₂ := actual_cyclic_world_support hHG V hV hSat hFibre χ₀ hs₂
  have hSup := actual_cyclic_cutoff_support_of_world H G hHG V hSat' J₀ hW₀
  have hJS := (actual_cyclic_cutoff_smooth_supported H G hHG V hV (tsupport J)
     (isClosed_tsupport J) hSup J₀ hS₀ (by
       intro q hq hqN
       have he := image_eq_zero_of_notMem_tsupport hqN
       exact (indicator_of_mem hq _).symm.trans he)).1
  have hJC : Continuous J := by
    have h := WP.V5.Stage1.FermiCollar.actual_complex_surface_continuous H (fun q => (J q : ℂ)) (hJS.of_le (by simp))
    have he : (Complex.re ∘ fun q : OrbitSurface H => (J q : ℂ)) = J :=
      funext (fun q => Complex.ofReal_re (J q))
    rw [← he]
    exact Complex.continuous_re.comp h
  have hJ (q : OrbitSurface H) : |J q| ≤ 1 := by
    by_cases hq : q ∈ OrbitSurface.projection H '' V
    · exact (congrArg abs (indicator_of_mem hq _)).trans_le (hB₀ _)
    · have he : J q = 0 := indicator_of_notMem hq _
      rw [he,abs_zero]
      exact zero_le_one
  have hK := P.cutoff_reference hHG V hV hSat' hFibre' κ₀ hS₁ hB₁ hs₁ hW₁
    κ A₁ B₁ hA₁ hL₁ hR₁ hRead₁
  have hX := P.cutoff_reference hHG V hV hSat' hFibre' χ₀ hS₂ hB₂ hs₂ hW₂
    χ A₂ B₂ hA₂ hL₂ hR₂ hRead₂
  have hOne₀ := actual_cyclic_cutoff_one_on_inner_support H G hHG V hSat' κ₀ J₀ hW₀ hOne₁
  have hOne' := actual_cyclic_cutoff_one_on_inner_support H G hHG V hSat' χ₀ κ₀ hW₁ hOne₂
  have hCast : tsupport (fun q => (K q : ℂ)) = tsupport K := by
    unfold tsupport
    congr 1
    ext q
    simp only [Function.mem_support,ne_eq,Complex.ofReal_eq_zero]
  refine ⟨hJC,hJ,hK,hX,fun q hq => hOne' q (hCast ▸ hq),?_⟩
  intro q
  by_cases h : J q = 0
  · rw [h,mul_zero,mul_zero]
  · have he : K q = 1 := hOne₀ q (subset_tsupport J h)
    have hq : K q ≠ 0 := fun hK₀ => one_ne_zero (he.symm.trans hK₀)
    have hx : X q = 1 := hOne' q (subset_tsupport K hq)
    rw [he,hx,one_mul,one_mul]

end WP.V5.Spectral.SchulzeExact
