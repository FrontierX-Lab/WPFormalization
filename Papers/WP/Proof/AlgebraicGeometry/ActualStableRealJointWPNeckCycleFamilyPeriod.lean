import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleFamilyLift

/-! Finite fibres yield a common lifting period locally. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Set Function
open scoped Topology

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces


theorem periodic_family_period {Z E B : Type*}
    [TopologicalSpace Z] [TopologicalSpace E] [TopologicalSpace B]
    {p : E → B} {s : Set B} (hc : IsCoveringMapOn p s)
    {f : Z → ℝ → B} (hf : Continuous (uncurry f)) (hs : ∀ z a, f z a ∈ s)
    (ht : ∀ z, Periodic (f z) 1) {F : Z → ℝ → E} (hF : Continuous (uncurry F))
    (h : ∀ z a, p (F z a) = f z a)
    (z : Z) (hfin : (p ⁻¹' {f z 0}).Finite) :
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ y in 𝓝 z, Periodic (F y) (k : ℝ) := by
  have hp (y : Z) (k : ℕ) : Periodic (f y) (k : ℝ) := by simpa using (ht y).nat_mul k
  have hz (y : Z) (k : ℕ) : p (F y k) = f y 0 := by rw [h]; simpa using hp y k 0
  let v : ℕ → ↥(p ⁻¹' {f z 0}) := fun n => ⟨F z n,hz z n⟩
  let _ := hfin.to_subtype
  obtain ⟨a,b,hab,heq⟩ := Finite.exists_ne_map_eq_of_infinite v
  obtain ⟨i,j,hl,hij⟩ : ∃ i j, i < j ∧ v i = v j := by
    rcases lt_or_gt_of_ne hab with h'|h'
    · exact ⟨a,b,h',heq⟩
    · exact ⟨b,a,h',heq.symm⟩
  have hm : F z i ∈ p ⁻¹' s := show p (F z i) ∈ s by rw [hz]; exact hs _ _
  obtain ⟨e,he,he'⟩ := hc.isLocalHomeomorphOn (F z i) hm
  have hu (n : ℕ) : Continuous fun y => F y n := hF.comp (continuous_id.prodMk continuous_const)
  have heq' : F z i = F z j := congrArg Subtype.val hij
  have hj : F z j ∈ e.source := heq' ▸ he
  refine ⟨j-i,by omega,?_⟩
  filter_upwards [(hu i).continuousAt (e.open_source.mem_nhds he),
    (hu j).continuousAt (e.open_source.mem_nhds hj)] with y h₁ h₂
  have heq : F y j = F y i := by
    apply e.injOn h₂ h₁
    rw [← he']
    exact (hz y j).trans (hz y i).symm
  let α : C(ℝ,B) := ⟨f y,hf.comp (continuous_const.prodMk continuous_id)⟩
  let A : C(ℝ,E) := ⟨F y,hF.comp (continuous_const.prodMk continuous_id)⟩
  let G : C(ℝ,E) := ⟨fun x => A (x + ((j - i : ℕ) : ℝ)), by fun_prop⟩
  have hG : G i = F y i := by
    change F y _ = _
    rw [Nat.cast_sub hl.le,add_sub_cancel,heq]
  have hG' : p ∘ G = α := funext fun x => (h y _).trans (hp y (j - i) x)
  have h' := hc.existsUnique_continuousMap_lifts α (a₀ := i) (h y i) (hs y)
  have he'' : G = A := h'.unique ⟨hG,hG'⟩ ⟨rfl,funext (h y)⟩
  exact fun x => DFunLike.congr_fun he'' x

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces
