import Papers.WP.Proof.Spectral.Huang.PositiveDensityLimit.LocalBound
import Mathlib.Analysis.Convex.Cone.Extension
import Papers.WP.Proof.Coefficients.V5PositiveRiesz.Representation

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.PositiveDensityRadon
open PositiveDensityLimit CriticalMeanProof Set MeasureTheory TopologicalSpace
open scoped _root_.Topology CompactlySupported

/-- Restrict a genuine compact smooth multiplier test to the open domain.
Its support remains compact because its ORIGINAL support lies inside (1,infinity). -/
def smoothRestriction : MultiplierTest →ₗ[ℝ] C_c(AboveOne,ℝ) where
  toFun phi :=
    { toFun := fun x => phi x
      continuous_toFun := phi.continuous.comp continuous_subtype_val
      hasCompactSupport' := by
        let K : Set AboveOne := Subtype.val ⁻¹' tsupport phi
        have he : Subtype.val '' K=tsupport phi := by
          ext x
          constructor
          · rintro ⟨y,hy,rfl⟩
            exact hy
          · intro hx
            exact ⟨⟨x,phi.tsupport_subset hx⟩,hx,rfl⟩
        have hk : IsCompact K := Subtype.isCompact_iff.mpr (he.symm ▸ phi.hasCompactSupport)
        apply exists_compact_iff_hasCompactSupport.mp
        refine ⟨K,hk,?_⟩
        intro x hx
        exact image_eq_zero_of_notMem_tsupport hx }
  map_add' := by intro phi chi;ext x;rfl
  map_smul' := by intro r phi;ext x;rfl

lemma smoothRestriction_apply (phi : MultiplierTest) (x : AboveOne) :
    smoothRestriction phi x=phi x := rfl

lemma smoothRestriction_injective : Function.Injective smoothRestriction := by
  intro phi chi he
  apply DFunLike.ext
  intro x
  by_cases hx : 1< x
  · exact congrArg (fun f : C_c(AboveOne,ℝ) => f ⟨x,hx⟩) he
  · have hp : phi x=0 := phi.zero_on_compl hx
    have hc : chi x=0 := chi.zero_on_compl hx
    rw [hp,hc]

lemma smoothRestriction_nonneg_iff (phi : MultiplierTest) :
    (∀ x : AboveOne,0≤ smoothRestriction phi x) ↔ ∀ x : ℝ,0≤ phi x := by
  constructor
  · intro h x
    by_cases hx : 1< x
    · exact h ⟨x,hx⟩
    · have hz : phi x=0 := phi.zero_on_compl hx
      rw [hz]
  · intro h x
    exact h x

/-- Smooth compact tests are order-cofinal in Cc((1,infinity)). This is
proved from genuine compact support, a smooth majorant and a true sup bound. -/
lemma smoothRestriction_order_cofinal (f : C_c(AboveOne,ℝ)) :
    ∃ phi : MultiplierTest,∀ x : AboveOne,0≤ smoothRestriction phi x+f x := by
  let K : Set ℝ := Subtype.val '' tsupport f
  have hk : IsCompact K := f.hasCompactSupport.image continuous_subtype_val
  have hk1 : K⊆Ioi 1 := by rintro _ ⟨x,_hx,rfl⟩;exact x.property
  obtain ⟨chi,hchi,hone⟩ := compact_multiplier_smooth_majorant K hk hk1
  obtain ⟨F,hFbound⟩ := f.hasCompactSupport.exists_bound_of_continuous f.continuous
  have hF : 0≤ F := (norm_nonneg (f ⟨2,by norm_num⟩)).trans (hFbound _)
  refine ⟨F • chi,?_⟩
  intro x
  change 0≤ F*chi x+f x
  by_cases hx : x∈tsupport f
  · rw [hone x ⟨x,hx,rfl⟩]
    have hf := hFbound x
    rw [Real.norm_eq_abs] at hf
    linarith [(abs_le.mp hf).1]
  · rw [image_eq_zero_of_notMem_tsupport hx,add_zero]
    exact mul_nonneg hF (hchi x)

end WP.V5.Spectral.PositiveDensityRadon
