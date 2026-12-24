import Papers.WP.Proof.External.ShortActualCutRealizationGeometry

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w z
namespace WP.V5.Stage1.OriginalIntersections
open Set WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry

/-- Every index of an actual cut realization represents a nonempty actual
open component. This is derived from componentEquiv/image_eq, with no added
nonempty-interior or topology field. -/
theorem cut_piece_intrinsicInterior_nonempty
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G}
    {A : AmbientRealization H} {T : MulticurveTopology.{u,v,w,z} G H}
    {g n k : ℕ} {o : T.Orbit g n k} {X : G.Moduli g n (fun _=>0)}
    {κ : Fin k→H.Primitive g n X} {hκ : T.orbitMem o X κ}
    (R : CutComponentRealization A T o X κ hκ) (c : Fin (T.cut o).components) :
    (intrinsicInterior (R.piece c).model).Nonempty := by
  obtain ⟨p,hp⟩:=ConnectedComponents.surjective_coe (R.componentEquiv.symm c)
  have hm : p.val∈(R.piece c).point '' intrinsicInterior (R.piece c).model := by
    rw [R.image_eq]
    refine ⟨p.property,?_⟩
    rw [hp,Equiv.apply_symm_apply]
  obtain ⟨q,hq,_⟩:=hm
  exact ⟨q,hq⟩

/-- The actual complete ambient Euler characteristic eventually exceeds
any fixed recording budget, uniformly over every cusp count. -/
theorem euler_lt_of_large_genus
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
    {g n : ℕ} (X : G.Moduli g n (fun _=>0)) (E : ℝ)
    (hg : Nat.ceil E+3≤g) : E<((A.model g n X).negativeEuler:ℝ) := by
  have he:=(A.model g n X).euler_eq
  rcases A.topology g n X with ⟨hgen,hcusp⟩
  rw [hgen,hcusp,A.cusped g n X] at he
  have hnat : Nat.ceil E<(A.model g n X).negativeEuler:=by omega
  exact (Nat.le_ceil E).trans_lt (by exact_mod_cast hnat)

end WP.V5.Stage1.OriginalIntersections
