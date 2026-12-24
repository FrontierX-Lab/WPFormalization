import Papers.WP.Proof.Geometry.ParabolicCylinder

noncomputable section
open scoped MatrixGroups UpperHalfPlane
open Set Topology

namespace WP.Geometry.HyperbolicCusps
open HyperbolicModel HyperbolicMargulis
open HyperbolicModel.Axial.AxisClassification

/-- Every nonidentity actual parabolic element determines an open embedded,
noncompact cusp cylinder in the same original orbit surface. Its primitive
root, real SL frame, shift, and finite root exponent are all constructed.
The input contains no assumed primitive root, normal form, or cusp model. -/
theorem exists_actual_embedded_parabolic_cusp (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (γ : Γ) (hγne : γ ≠ 1)
    (ht : |Matrix.trace (γ : SL(2, ℝ)).val| = 2)
    (e : ℝ) (he : 0 < e) (hesmall : e ≤ 1 / 4) :
    ∃ (δ : Γ) (P : SL(2, ℝ)) (q : ℝ) (m : ℕ),
      q ≠ 0 ∧ 0 < m ∧ γ = δ ^ m ∧
      |Matrix.trace (δ : SL(2, ℝ)).val| = 2 ∧
      (∀ η : Γ, ∀ k : ℕ, 2 ≤ k → η ^ k ≠ δ) ∧
      (inFrame P δ = unipotent q ∨ inFrame P δ = -unipotent q) ∧
      displacementRegion δ e = (fun z : ℍ => P • z) '' horoball q e ∧
      IsOpenEmbedding (fun p : cyclicCusp δ e => cuspInclusion Γ δ p.val) ∧
      Nonempty (cyclicCusp δ e ≃ₜ
        AddCircle q × Ioi (Real.log (|q| / (2 * Real.sinh e)))) ∧
      ¬ CompactSpace (cyclicCusp δ e) := by
  obtain ⟨P,δ,q,m,hq,hm,hform,_,htrace,hprim,hroot,_⟩ :=
    exists_actual_parabolic_cusp_frame Γ γ hγne ht
  have hδne : δ ≠ 1 := by
    intro hδ
    exact hγne (by simpa only [hδ,one_pow] using hroot)
  exact ⟨δ,P,q,m,hq,hm,hroot,htrace,hprim,hform,
    displacementRegion_horoball P δ q e he hform,
    cuspInclusion_isOpenEmbedding Γ δ hδne htrace hprim e hesmall,
    ⟨cyclicCuspProductHomeomorph P δ q hform hq e he⟩,
    not_compactSpace_cyclicCusp P δ q hform hq e he⟩

end WP.Geometry.HyperbolicCusps
