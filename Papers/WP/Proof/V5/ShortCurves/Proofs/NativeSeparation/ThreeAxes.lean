import Papers.WP.Proof.V5.ShortCurves.Proofs.NativeSeparation.SimpleAxes

noncomputable section
universe u v
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.NativeSeparation
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry Set
open WP.Geometry.HyperbolicModel.Axial Classification
open WP.V5.Stage1.CollarExcursions

lemma conjugate_matrix_representation (S : QuotientSurface.{u}) (d δ : S.Γ)
    (M N : SL(2, ℝ)) (hM : ∀ z : ℍ, d.val z = M • z)
    (hN : ∀ z : ℍ, δ.val z = N • z) (z : ℍ) :
    (δ⁻¹*d*δ).val z = (N⁻¹*M*N) • z :=
  actual_matrix_mul_representation S (δ⁻¹*d) δ (N⁻¹*M) N
    (actual_matrix_mul_representation S δ⁻¹ d N⁻¹ M
      (actual_matrix_inv_representation S δ N hN) hM) hN z

lemma source_axis_intersection_of_conjugate_power (S : QuotientSurface.{u})
    (C : PrimitiveGeometry.{u,v} S) (α : C.Primitive) (M : SL(2, ℝ))
    (hM : ∀ z : ℍ, (C.representative α).deck.val z = M • z)
    (δ : S.Γ) (N : SL(2, ℝ)) (hN : ∀ z : ℍ, δ.val z = N • z)
    (n : ℤ) (hc : δ⁻¹*(C.representative α).deck*δ=(C.representative α).deck^n) :
    ∃ s t : ℝ, hyperbolicAxis M (actual_primitive_matrix_hyperbolic S C α M hM) s =
      N • hyperbolicAxis M (actual_primitive_matrix_hyperbolic S C α M hM) t := by
  apply axis_intersection_of_action_conjugate_power M N _ n
  intro z
  rw [←conjugate_matrix_representation S (C.representative α).deck δ M N hM hN z,hc]
  exact (WP.V5.Stage1.NativeCyclic.matrix_zpow_representation S
    (C.representative α).deck M hM n z).symm

/-- All three disjointness inputs of sharp collar separation follow on the
original source deck action from simplicity and noncyclicity of this translate. -/
theorem source_simple_axis_three_disjoint (B : BorderedGeometry.{u,v})
    (α : B.curves.Primitive) (hsimple : SimpleTrace B α) (M : SL(2, ℝ))
    (hM : ∀ z : ℍ, (B.curves.representative α).deck.val z = M • z)
    (δ : B.surface.Γ) (N : SL(2, ℝ)) (hN : ∀ z : ℍ, δ.val z = N • z)
    (hnot : ¬ ∃ n : ℤ, δ=(B.curves.representative α).deck^n) :
    let hH := actual_primitive_matrix_hyperbolic B.surface B.curves α M hM
    Disjoint (range (hyperbolicAxis M hH))
      (range (fun t => N • hyperbolicAxis M hH t)) ∧
    Disjoint (range (fun t => N • hyperbolicAxis M hH t))
      (range (fun t => M • (N • hyperbolicAxis M hH t))) ∧
    Disjoint (range (hyperbolicAxis M hH))
      (range (fun t => (N*M*N⁻¹) • hyperbolicAxis M hH t)) := by
  let d := (B.curves.representative α).deck
  let hH := actual_primitive_matrix_hyperbolic B.surface B.curves α M hM
  have hNi := actual_matrix_inv_representation B.surface δ N hN
  have hconj := conjugate_matrix_representation B.surface d δ M N hM hN
  have hconji := conjugate_matrix_representation B.surface d δ⁻¹ M N⁻¹ hM hNi
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [Set.disjoint_left]
    rintro z ⟨s,hs⟩ ⟨t,ht⟩
    exact hnot (source_canonical_axis_intersection_power B α hsimple M hM δ N hN s t
      (hs.trans ht.symm))
  · rw [Set.disjoint_left]
    rintro z ⟨s,hs⟩ ⟨t,ht⟩
    have he : hyperbolicAxis M hH s = (N⁻¹*M*N) • hyperbolicAxis M hH t := by
      have hh := congrArg (fun z : ℍ => N⁻¹ • z) (hs.trans ht.symm)
      simpa only [mul_smul,inv_smul_smul] using hh
    obtain ⟨n,hn⟩ := source_canonical_axis_intersection_power B α hsimple M hM
      (δ⁻¹*d*δ) (N⁻¹*M*N) hconj s t he
    obtain ⟨u,v,huv⟩ := source_axis_intersection_of_conjugate_power B.surface B.curves α
      M hM δ N hN n hn
    exact hnot (source_canonical_axis_intersection_power B α hsimple M hM δ N hN u v huv)
  · rw [Set.disjoint_left]
    rintro z ⟨s,hs⟩ ⟨t,ht⟩
    have hrep : ∀ z : ℍ, (δ*d*δ⁻¹).val z = (N*M*N⁻¹) • z := by
      simpa only [inv_inv] using hconji
    obtain ⟨n,hn⟩ := source_canonical_axis_intersection_power B α hsimple M hM
      (δ*d*δ⁻¹) (N*M*N⁻¹) hrep s t (hs.trans ht.symm)
    obtain ⟨u,v,huv⟩ := source_axis_intersection_of_conjugate_power B.surface B.curves α
      M hM δ⁻¹ N⁻¹ hNi n (by simpa only [inv_inv] using hn)
    have he : hyperbolicAxis M hH v = N • hyperbolicAxis M hH u := by
      have hh := congrArg (fun z : ℍ => N • z) huv
      simpa only [smul_inv_smul] using hh.symm
    exact hnot (source_canonical_axis_intersection_power B α hsimple M hM δ N hN v u he)

end WP.V5.Stage1.NativeSeparation
