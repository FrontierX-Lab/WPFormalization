import Papers.WP.Proof.AlgebraicGeometry.ActualOpenNodalFibre
import Papers.WP.Proof.AlgebraicGeometry.ActualStableArtinPairOpens

/-! The affine lifting problem implies unobstructedness for stable marked curves. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.PencilSlice

open WP.Geometry.Prestable

variable {g n : ℕ}

/-- The only deformation problem needed on affine pieces. There are no
marked sections, overlap data, or properness conditions on the lift. -/
def AffineLifting : Prop :=
  ∀ {A : Type} [CommRing A] [IsLocalRing A] [IsArtinianRing A]
    (σ : ℂ →+* A) (ρ : A →+* ℂ), ρ.comp σ = RingHom.id ℂ →
    ∀ x : A, x ≠ 0 → x ∈ IsLocalRing.maximalIdeal A →
      (∀ b ∈ IsLocalRing.maximalIdeal A, b * x = 0) →
      ∀ {X : Scheme.{0}} [IsAffine X] (q : X ⟶ Spec (CommRingCat.of (A ⧸ Ideal.span {x})))
        [Flat q] [LocallyOfFiniteType q], HasActualNodalFieldFibres q →
        ∃ (Z : Scheme.{0}) (p : Z ⟶ Spec (CommRingCat.of A)) (i : X ⟶ Z),
          IsAffine Z ∧ Flat p ∧ LocallyOfFiniteType p ∧
            IsPullback i q p (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {x}))))

theorem open_nodal {T : Scheme.{0}} (F : StableMarkedCurveFamily T g n)
    (U : F.prestable.curve.Opens) : HasActualNodalFieldFibres (U.ι ≫ F.prestable.projection) := by
  intro K _ y
  let p := F.prestable.projection
  let t := pullback.map (U.ι ≫ p) y p y U.ι (𝟙 _) (𝟙 T)
    (by simp) (by simp)
  let : IsOpenImmersion t := MorphismProperty.pullbackMap (P := @IsOpenImmersion)
    (inferInstance : IsOpenImmersion U.ι) (inferInstance : IsOpenImmersion (𝟙 _))
      rfl (Category.id_comp _).symm
  have ht : t ≫ pullback.snd p y = pullback.snd (U.ι ≫ p) y := by simp [t]
  rw [← ht]
  exact atWorstNodal_openImmersion _ _ (F.prestable.geometricFibres K y).nodal

theorem Unobstructed.of_affine_lifts (lift : AffineLifting) : Unobstructed g n := by
  apply Unobstructed.of_flat_lifts
  intro A _ _ _ σ ρ hρ e he hm hk F
  let I := Ideal.span ({e} : Set A)
  have hs : Function.Surjective ρ := fun z => ⟨σ z, DFunLike.congr_fun hρ z⟩
  have hI : I ≤ IsLocalRing.maximalIdeal A := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hm)
  let : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr
    (hI.trans_lt (IsLocalRing.maximalIdeal.isMaximal A).lt_top).ne
  let : IsLocalRing (A ⧸ I) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  let u := Ideal.Quotient.lift I ρ (show I ≤ RingHom.ker ρ by
    rw [IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective ρ hs)]
    exact hI)
  have hu : Function.Surjective u := fun z =>
    ⟨Ideal.Quotient.mk I (σ z), DFunLike.congr_fun hρ z⟩
  obtain ⟨U, V, hU, hV, hc, hS⟩ := ArtinGlue.artin_opens u hu F
  let q := F.prestable.projection
  let : Flat q := F.prestable.flat
  let : IsProper q := F.prestable.proper
  let : F.prestable.curve.IsSeparated := ⟨by rw [← terminal.comp_from q]; infer_instance⟩
  let : IsAffine U.toScheme := hU
  let : IsAffine V.toScheme := hV
  let : IsAffine (U ⊓ V : F.prestable.curve.Opens).toScheme := hU.inf hV
  let : Smooth ((U ⊓ V : F.prestable.curve.Opens).ι ≫ q) := by
    rw [← F.prestable.curve.homOfLE_ι (show U ⊓ V ≤ V from inf_le_right), Category.assoc]
    exact inferInstanceAs (Smooth (_ ≫ V.ι ≫ F.prestable.projection))
  obtain ⟨X, p, a, _, _, _, ha⟩ := lift σ ρ hρ e he hm hk (U.ι ≫ q) (open_nodal F U)
  obtain ⟨Y, r, b, _, _, _, hb⟩ := lift σ ρ hρ e he hm hk (V.ι ≫ q) (open_nodal F V)
  exact ArtinGlue.glue_overlap he (hk e hm) hk hc ha hb

end WP.AlgebraicGeometry.MarkedCurves.PencilSlice
