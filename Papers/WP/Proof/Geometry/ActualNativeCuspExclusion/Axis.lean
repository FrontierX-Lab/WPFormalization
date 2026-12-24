import Papers.WP.Proof.Geometry.ActualNativeCyclicFaces.PrimitiveStabilizer
import Papers.WP.Proof.Geometry.ParabolicCuspConjugacy

/-! OWN incompatibility of a genuine primitive hyperbolic axis with powers
of an actual parabolic, using primitivity and the exact original SL trace. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.NativeCuspExclusion
open Set WP.External.HyperbolicPacking WP.Geometry.HyperbolicModel
open PrimitiveAxisBridge WP.Geometry.HyperbolicCusps

/-- A primitive axis cannot belong to the power group of ANY trace-two
matrix. Integer powers of every sign, including zero, are retained. -/
theorem primitive_axis_not_mem_parabolic_powers
    (Γ:Subgroup SL(2,ℝ)) [IsCancelSMul Γ ℍ]
    (p:Γ) (hp:|Matrix.trace (p:SL(2,ℝ)).val|=2)
    (u:PrimitiveAxis (DeckGroup Γ) univ) :
    (deckEquiv Γ).symm u.deck∉Subgroup.zpowers p := by
  let g:Γ:=(deckEquiv Γ).symm u.deck
  have hd:u.deck=deckEquiv Γ g:=((deckEquiv Γ).apply_symm_apply u.deck).symm
  have hh:=representedAxis_hyperbolic Γ u g hd
  have hgne:g≠1:=by
    intro he
    norm_num [he,Matrix.trace_fin_two] at hh
  have hprim : ∀ a : Γ, ∀ m : ℕ, 2 ≤ m → a ^ m ≠ g := by
    intro a m hm he
    apply u.primitive (deckEquiv Γ a) m hm
    rw [←map_pow,he,←hd]
  intro hmem
  obtain ⟨n,hn⟩:=Subgroup.mem_zpowers_iff.mp hmem
  rcases primitive_zpow_exponent p g hgne hprim n hn.symm with h1|hneg
  · have he:g=p:=by simpa only [h1,zpow_one] using hn.symm
    rw [he,hp] at hh
    exact (lt_irrefl (2:ℝ)) hh
  · have he:g=p⁻¹:=by simpa only [hneg,zpow_neg_one] using hn.symm
    rw [he,Subgroup.coe_inv,WP.Geometry.HyperbolicModel.Axial.Uniqueness.trace_inv,hp] at hh
    exact (lt_irrefl (2:ℝ)) hh

end WP.V5.Stage1.NativeCuspExclusion
