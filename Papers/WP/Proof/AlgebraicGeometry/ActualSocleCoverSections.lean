import Papers.WP.Proof.AlgebraicGeometry.ActualSocleCoverCorrection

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

set_option maxHeartbeats 1100000 in
-- Compare both sides of the desired equality on all the original affine opens.
theorem lift_sections [X.IsSeparated] [IsAffine Y]
    (i : Z ⟶ X) (j : Y ⟶ X) [IsClosedImmersion i] [IsClosedImmersion j]
    (E : Γ(X, ⊤))
    (hI : ∀ (U : X.Opens), IsAffineOpen U → ∀ d : Γ(X, U),
      i.app U d = 0 ↔ res le_top E ∣ d)
    (hJ : ∀ (U : X.Opens), IsAffineOpen U → ∀ d : Γ(X, U),
      j.app U d = 0 ↔ res le_top E * d = 0)
    (O : Fin n → X.Opens) (hO : ∀ k, IsAffineOpen (O k)) (h : iSup O = ⊤) :
    Function.Surjective i.appTop := by
  intro c
  choose a ha using fun k => i.app_surjective _ (hO k) (res le_top c)
  have hdiff (k l : Fin n) :
      ∃ d : Γ(X, O k ⊓ O l), res le_top E * d =
        res inf_le_right (a l) - res inf_le_left (a k) := by
    have hi : i.app (O k ⊓ O l) (res inf_le_right (a l) - res inf_le_left (a k)) = 0 := by
      rw [map_sub, app_res, app_res, ha, ha, res_res, res_res, sub_self]
    obtain ⟨d, hd⟩ := (hI _ ((hO k).inf (hO l)) _).mp hi
    exact ⟨d, hd.symm⟩
  choose d hd using hdiff
  obtain ⟨b, hb⟩ := correct j E hJ O hO h a d hd
  obtain ⟨s, hs, _⟩ := TopCat.Sheaf.existsUnique_gluing' X.sheaf O ⊤
    (fun _ => homOfLE le_top) h.ge (fun k => a k - res le_top E * b k) hb
  refine ⟨s, ?_⟩
  apply TopCat.Sheaf.eq_of_locally_eq' Z.sheaf (fun k => i ⁻¹ᵁ O k) ⊤
    (fun _ => homOfLE le_top) (pre_cover i O h).ge
  intro k
  have hu : res (show O k ≤ ⊤ from le_top) s = a k - res le_top E * b k := hs k
  change res (i.preimage_mono (show O k ≤ ⊤ from le_top)) (i.app ⊤ s) = _
  rw [← app_res i (show O k ≤ ⊤ from le_top), hu, map_sub, ha,
    (hI _ (hO k) _).mpr (dvd_mul_right _ _), sub_zero]
  rfl
set_option maxHeartbeats 1050000 in
-- The original affinization is proper and quasi-finite using the genuine finite source map.
/-- An affine surjection with finite sections detects affineness over any affine base. -/
theorem affine_of_finite_sections
    {K : Type} [CommRing K] {N : Scheme.{0}} [X.IsSeparated] [CompactSpace X]
    (q : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType q]
    (f : N ⟶ X) [Surjective f] [IsAffine N] (hF : f.appTop.hom.Finite) : IsAffine X := by
  let c := X.toSpecΓ
  let ρ := Spec.map ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ q.appTop)
  have hq : c ≫ ρ = q := by
    change X.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ q.appTop) = _
    rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality,
      Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  let _ : LocallyOfFiniteType (c ≫ ρ) := hq.symm ▸ inferInstanceAs (LocallyOfFiniteType q)
  let _ : LocallyOfFiniteType c := locallyOfFiniteType_of_comp c ρ
  let _ : IsFinite (Spec.map f.appTop) := (IsFinite.SpecMap_iff _).mpr hF
  let _ : IsFinite (f ≫ c) := by
    change IsFinite (f ≫ X.toSpecΓ)
    rw [Scheme.toSpecΓ_naturality]
    infer_instance
  let _ : UniversallyClosed c := UniversallyClosed.of_comp_surjective f c
  let _ : IsProper c := ⟨⟩
  let _ : LocallyQuasiFinite c := by
    apply LocallyQuasiFinite.of_finite_preimage_singleton c
    intro y
    have hFinite := ((f ≫ c).finite_preimage_singleton y).image f
    refine hFinite.subset ?_
    intro x hx
    obtain ⟨z, rfl⟩ := f.surjective x
    refine ⟨z, ?_, rfl⟩
    simpa only [Set.mem_preimage, Scheme.Hom.comp_apply] using hx
  let _ : IsFinite c := IsFinite.of_isProper_of_locallyQuasiFinite c
  exact isAffine_of_isAffineHom c


theorem affine_of_socle_equations {A : Type} [CommRing A] [X.IsSeparated]
    (q : X ⟶ Spec (CommRingCat.of A)) [LocallyOfFiniteType q] [IsAffine Y] [IsAffine Z]
    (i : Z ⟶ X) (j : Y ⟶ X) [IsClosedImmersion i] [Surjective i] [IsClosedImmersion j]
    (E : Γ(X, ⊤))
    (hI : ∀ (U : X.Opens), IsAffineOpen U → ∀ d : Γ(X, U),
      i.app U d = 0 ↔ res le_top E ∣ d)
    (hJ : ∀ (U : X.Opens), IsAffineOpen U → ∀ d : Γ(X, U),
      j.app U d = 0 ↔ res le_top E * d = 0) : IsAffine X := by
  let : CompactSpace ↥X := Function.Surjective.compactSpace i.continuous i.surjective
  let C := X.affineCover.finiteSubcover
  let e := (Fintype.equivFin C.I₀).symm
  let U (k : Fin (Fintype.card C.I₀)) := (C.f (e k)).opensRange
  have hU (k : Fin (Fintype.card C.I₀)) : IsAffineOpen (U k) := by
    let : IsAffine (C.X (e k)) := by dsimp [C]; infer_instance
    exact isAffineOpen_opensRange (C.f (e k))
  have hCover : iSup U = ⊤ :=
    (e.surjective.iSup_comp (fun k => (C.f k).opensRange)).trans C.iSup_opensRange
  exact affine_of_finite_sections q i
    (RingHom.Finite.of_surjective _ (lift_sections i j E hI hJ U hU hCover))

end WP.AlgebraicGeometry.MarkedCurves.SocleCover
