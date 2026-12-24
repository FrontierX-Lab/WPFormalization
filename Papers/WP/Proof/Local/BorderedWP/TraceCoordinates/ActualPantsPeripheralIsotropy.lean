import Papers.WP.Proof.Geometry.FreeGroupPeripheralAutomorphism
import Papers.WP.Proof.Local.BorderedWP.TraceCoordinates.ReferenceLabelledMeridians
import Papers.WP.Proof.Local.BorderedWP.TraceCoordinates.ReferenceTripleAssembly
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualPantsOrbifoldMass
import Papers.WP.Proof.Local.WeilPetersson.ActualGeometricMarkingGroup

/-! The original labelled pants have trivial geometric isotropy. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function MeasureTheory
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation
open WP.V5.Local.WPSource WP.V5.Local.Joint WP.V5.Spectral.Classical
open scoped ENNReal

namespace WP.V5.Local.BorderedWP.TraceCoordinates

private theorem conjugate_inv {G : Type*} [Group G] {a b : G} (h : IsConj a b) :
    IsConj a⁻¹ b⁻¹ := by
  obtain ⟨x, hx⟩ := isConj_iff.mp h
  exact isConj_iff.mpr ⟨x, conj_inv.symm.trans (congrArg Inv.inv hx)⟩

private theorem preserves_original_label {R : CofiniteSurfaceGroup} {P : PeripheralSystem R.val 3}
    {f : MulAut (Deck R.val)} (hf : PreservesPeripheralLabels P f)
    (x : Deck R.val) (j : Fin 3)
    (hx : ∃ c : Deck R.val, x = c * P.generator j * c⁻¹ ∨ x = c * (P.generator j)⁻¹ * c⁻¹) :
    IsConj x (f x) := by
  obtain ⟨c, hc⟩ := hf j
  have h := isConj_iff.mpr ⟨c, hc.symm⟩
  obtain ⟨d, hd | hd⟩ := hx
  · have he := isConj_iff.mpr ⟨d, hd.symm⟩
    exact he.symm.trans (h.trans (f.toMonoidHom.map_isConj he))
  · have he := isConj_iff.mpr ⟨d, hd.symm⟩
    have hInv : IsConj (P.generator j)⁻¹ (f ((P.generator j)⁻¹)) := by
      rw [map_inv]
      exact conjugate_inv h
    exact he.symm.trans (hInv.trans (f.toMonoidHom.map_isConj he))

private theorem actual_free_basis {R : CofiniteSurfaceGroup}
    (E : FundamentalGroup PantsInterior pantsInteriorBasepoint ≃* Deck R.val)
    (b : Deck R.val)
    (hb : b = E pantsInteriorRightMeridian ∨ b = (E pantsInteriorRightMeridian)⁻¹) :
    ∃ B : FreeGroup Bool ≃* Deck R.val,
      B (FreeGroup.of false) = E pantsInteriorLeftMeridian ∧ B (FreeGroup.of true) = b := by
  let a := E pantsInteriorLeftMeridian
  let f : FreeGroup Bool →* Deck R.val := FreeGroup.lift fun j => if j then b else a
  have haF : f (FreeGroup.of false) = a := by simp [f]
  have hbF : f (FreeGroup.of true) = b := by simp [f]
  obtain ⟨g, hga, hgb⟩ :
      ∃ g : Deck R.val →* FreeGroup Bool, g a = FreeGroup.of false ∧
        g b = FreeGroup.of true := by
    rcases hb with h | h
    · obtain ⟨g, h₀, h₁⟩ := exists_pantsInterior_hom_on_meridians
        (FreeGroup.of false) (FreeGroup.of true)
      exact ⟨g.comp E.symm.toMonoidHom, by simp [a, h₀], by simp [h, h₁]⟩
    · obtain ⟨g, h₀, h₁⟩ := exists_pantsInterior_hom_on_meridians
        (FreeGroup.of false) (FreeGroup.of true)⁻¹
      exact ⟨g.comp E.symm.toMonoidHom, by simp [a, h₀], by simp [h, h₁]⟩
  have hComp : g.comp f = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro r
    cases r
    · change g (f (FreeGroup.of false)) = FreeGroup.of false
      rw [haF, hga]
    · change g (f (FreeGroup.of true)) = FreeGroup.of true
      rw [hbF, hgb]
  have hInjective : Function.Injective f :=
    (show Function.LeftInverse g f from fun x => DFunLike.congr_fun hComp x).injective
  have hRange : f.range = ⊤ := by
    apply top_unique
    rw [← (reference_meridians_generate_noncommute E).1, Subgroup.closure_le]
    rintro x (rfl | rfl)
    · exact ⟨FreeGroup.of false, haF⟩
    · rcases hb with h | h
      · exact ⟨FreeGroup.of true, hbF.trans h⟩
      · exact ⟨(FreeGroup.of true)⁻¹, by rw [map_inv, hbF, h, inv_inv]⟩
  exact ⟨MulEquiv.ofBijective f ⟨hInjective, f.range_eq_top.mp hRange⟩, haF, hbF⟩

/-- Every automorphism of the actual reference pants deck preserving the
original oriented labels is an inner automorphism. -/
theorem actual_pants_peripheral_automorphism_inner {R : CofiniteSurfaceGroup}
    {P : PeripheralSystem R.val 3} (D : ReferencePants R P 0)
    (f : MulAut (Deck R.val)) (hf : PreservesPeripheralLabels P f) :
    ∃ c : Deck R.val, f = MulAut.conj c := by
  obtain ⟨E, i, j, _, hLeft, hRight⟩ := reference_labelled_meridians R P D
  obtain ⟨b, hb, k, _, _, hk⟩ :=
    reference_original_product_from_labelled_meridians R P E i j hLeft hRight
  let a := E pantsInteriorLeftMeridian
  obtain ⟨B, hBa, hBb⟩ := actual_free_basis E b hb
  have haF := preserves_original_label hf a i hLeft
  have hbF : IsConj b (f b) := by
    rcases hb with h | h
    · exact preserves_original_label hf b j (h.symm ▸ hRight)
    · rw [h, map_inv]
      exact conjugate_inv (preserves_original_label hf (E pantsInteriorRightMeridian) j hRight)
  have habF : IsConj (a * b) (f (a * b)) := by
    have h := conjugate_inv (preserves_original_label hf (a * b)⁻¹ k hk)
    simpa only [map_inv, inv_inv] using h
  let F := (B.symm.toMonoidHom.comp f.toMonoidHom).comp B.toMonoidHom
  have mapLabels {x : FreeGroup Bool} (hx : IsConj (B x) (f (B x))) : IsConj x (F x) := by
    change IsConj x (B.symm (f (B x)))
    simpa only [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] using
      B.symm.toMonoidHom.map_isConj hx
  obtain ⟨c, hC⟩ := WP.FreeGroupPeripheral.inner_of_preserves_peripheral_classes F
    (mapLabels (by rw [hBa]; exact haF))
    (mapLabels (by rw [hBb]; exact hbF))
    (mapLabels (by rw [map_mul, hBa, hBb]; exact habF))
  refine ⟨B c, MulEquiv.ext fun x => ?_⟩
  have hAt := congrArg B (DFunLike.congr_fun hC (B.symm x))
  simpa [F, MulAut.conj_apply] using hAt

/-- The labelled pants' geometric mapping class group is trivial. -/
theorem actual_pants_mappingClass_subsingleton {R : CofiniteSurfaceGroup}
    {P : PeripheralSystem R.val 3} (D : ReferencePants R P 0)
    (M : GeometricMarkingGroup P) : Subsingleton (MappingClass P M) := by
  let := M.inner_normal
  have hOne (x : MappingClass P M) : x = 1 := by
    obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective M.inner x
    apply (QuotientGroup.eq_one_iff b).mpr
    exact (M.inner_mem b).mpr (actual_pants_peripheral_automorphism_inner D b.val
      ((M.geometric_mem b.val).mp b.property).1)
  exact ⟨fun x y => (hOne x).trans (hOne y).symm⟩

/-- The physical WP orbifold measure of a three-holed sphere has total
mass one, at every original boundary length. -/
theorem actual_pants_orbifold_mass_one_of_labelled_peripherals {R : CofiniteSurfaceGroup}
    {P : PeripheralSystem R.val 3} {D : ReferencePants R P 0}
    {L : Fin 3 → ℝ} (F : ClassicalFNCoordinates D L)
    {M : GeometricMarkingGroup P} {C : InversePrecompositionAction P L M}
    {ν : Measure (Moduli P L)} (O : OrbifoldMeasureCharts P F M C ν) : ν univ = 1 := by
  let := actual_pants_mappingClass_subsingleton D M
  rw [actual_pants_orbifold_mass F O]
  simp [Nat.card_unique]

end WP.V5.Local.BorderedWP.TraceCoordinates
