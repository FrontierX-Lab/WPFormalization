import Papers.WP.Proof.AlgebraicGeometry.ActualSocleCoverCocycle

/-! Lifting global functions along a one-dimensional square-zero thickening. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.MarkedCurves

namespace WP.AlgebraicGeometry.MarkedCurves.SocleCover

variable {X Y Z : Scheme.{0}} {U V W : X.Opens} {n : ℕ}

theorem affineH1_zero (Y : Scheme.{0}) [IsAffine Y] :
    letI := structureHasExt Y
    Subsingleton ((structureAb Y).H 1) := by
  let O := SheafOfModules.unit Y.ringCatSheaf
  let e : SheafOfModules.free (R := Y.ringCatSheaf) PUnit ≅ O :=
    coproductUniqueIso (fun _ : PUnit => O)
  let : O.IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent Y.ringCatSheaf).prop_of_iso e inferInstance
  exact actualAffineModule_nativeH1_zero O

theorem pre_cover (j : Y ⟶ X) (O : Fin n → X.Opens) (h : iSup O = ⊤) :
    (⨆ k, j ⁻¹ᵁ O k) = ⊤ := by
  rw [← j.preimage_iSup, h, j.preimage_top]

set_option maxHeartbeats 900000 in
-- The additive and ring valued restrictions here are the same actual sheaf maps.
theorem correct [X.IsSeparated] [IsAffine Y] (j : Y ⟶ X) [IsClosedImmersion j]
    (E : Γ(X, ⊤))
    (hJ : ∀ (U : X.Opens), IsAffineOpen U → ∀ d : Γ(X, U),
      j.app U d = 0 ↔ res le_top E * d = 0)
    (O : Fin n → X.Opens) (hO : ∀ k, IsAffineOpen (O k)) (h : iSup O = ⊤)
    (a : ∀ k, Γ(X, O k)) (d : ∀ k l, Γ(X, O k ⊓ O l))
    (hd : ∀ k l, res le_top E * d k l =
      res inf_le_right (a l) - res inf_le_left (a k)) :
    ∃ b : ∀ k, Γ(X, O k), ∀ k l,
      res inf_le_left (a k - res le_top E * b k) =
      res inf_le_right (a l - res le_top E * b l) := by
  let := structureHasExt Y
  obtain ⟨v, hv⟩ := exists_finiteOpenCech_difference_of_nativeH1_zero
    (structureAb Y) (affineH1_zero Y) _ (pre_cover j O h) _
    (difference_cocycle j E hJ O hO a d hd)
  choose b hb using fun k => j.app_surjective _ (hO k) (v k)
  refine ⟨b, fun k l => ?_⟩
  let S := O k ⊓ O l
  have h₁ : S ≤ O k := inf_le_left
  have h₂ : S ≤ O l := inf_le_right
  have hw : res (j.preimage_mono h₂) (j.app _ (b l)) -
      res (j.preimage_mono h₁) (j.app _ (b k)) = j.app S (d k l) := by
    rw [hb, hb]
    have q := hv k l (j ⁻¹ᵁ S) (j.preimage_mono h₁) (j.preimage_mono h₂)
    refine q.trans ?_
    change Y.presheaf.map (𝟙 (op (j ⁻¹ᵁ S))) (j.app S (d k l)) = _
    rw [Y.presheaf.map_id]
    rfl
  have hm : res le_top E * (res h₂ (b l) - res h₁ (b k) - d k l) = 0 := by
    rw [← hJ _ ((hO k).inf (hO l)), map_sub, map_sub, app_res, app_res, hw, sub_self]
  rw [mul_sub, mul_sub, hd] at hm
  rw [map_sub, map_sub, map_mul, map_mul, res_res, res_res]
  linear_combination hm

end WP.AlgebraicGeometry.MarkedCurves.SocleCover
