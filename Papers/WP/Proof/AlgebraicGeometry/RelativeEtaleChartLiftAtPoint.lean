import Papers.WP.Proof.AlgebraicGeometry.RelativeEtaleAffineChartLiftAtPoint

/-! An actual pointed étale scheme chart on a quotient lifts on an affine neighborhood of its source point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial

universe w

namespace WP.AlgebraicGeometry

variable {R S : Type w} [CommRing R] [CommRing S] [Algebra R S]
  {U : Scheme.{w}} (f : U ⟶ Spec (CommRingCat.of S)) [Etale f]

/-- Shrinking an actual étale chart on the quotient around a chosen point produces an actual Cartesian lift. -/
theorem etaleSchemeChartLiftAtPoint (h : Function.Surjective (algebraMap R S)) (x : U) :
    ∃ (V : Scheme.{w}) (j : V ⟶ U) (Q : StandardEtalePair R) (i : V ⟶ Spec (CommRingCat.of Q.Ring)),
      IsOpenImmersion j ∧ x ∈ Set.range j ∧ Etale (Spec.map (CommRingCat.ofHom (algebraMap R Q.Ring))) ∧
      IsPullback i (j ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap R Q.Ring)))
        (Spec.map (CommRingCat.ofHom (algebraMap R S))) := by
  obtain ⟨W, hW, hxW, _⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : U.Opens) from trivial)
  let : IsAffine W.toScheme := hW
  let T := Scheme.Γ.obj (Opposite.op W.toScheme)
  let cover : Spec T ⟶ U := W.toScheme.isoSpec.inv ≫ W.ι
  let p : Spec T := W.toScheme.isoSpec.hom ⟨x, hxW⟩
  have hp : cover p = x := by
    change W.ι (W.toScheme.isoSpec.inv (W.toScheme.isoSpec.hom ⟨x, hxW⟩)) = x
    have hI := congrArg (fun m : W.toScheme ⟶ W.toScheme => m ⟨x, hxW⟩) W.toScheme.isoSpec.hom_inv_id
    calc
      _ = W.ι ((𝟙 W.toScheme) ⟨x, hxW⟩) := by
        simpa only [Scheme.Hom.comp_apply] using congrArg W.ι hI
      _ = x := rfl
  let : IsOpenImmersion cover := inferInstanceAs (IsOpenImmersion (W.toScheme.isoSpec.inv ≫ W.ι))
  let : Algebra S T := (Spec.preimage (cover ≫ f)).hom.toAlgebra
  have hCoeff : Spec.map (CommRingCat.ofHom (algebraMap S T)) = cover ≫ f := Spec.map_preimage _
  have hEtale : Etale (Spec.map (CommRingCat.ofHom (algebraMap S T))) := by rw [hCoeff]; infer_instance
  let : Algebra.Etale S T := (RingHom.etale_algebraMap).mp
    ((HasRingHomProperty.Spec_iff (P := @Etale)).mp hEtale)
  obtain ⟨g, Q, i, _, hEt, hPull, t, ht⟩ := etaleAffineChartLiftAtPoint h p
  let j' := Spec.map (CommRingCat.ofHom (algebraMap T (Localization.Away g)))
  let j := j' ≫ cover
  have hBase : j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away g))) := by
    change (j' ≫ cover) ≫ f = _
    rw [Category.assoc, ← hCoeff]
    unfold j'
    rw [← Spec.map_comp]
    rfl
  refine ⟨Spec (CommRingCat.of (Localization.Away g)), j, Q, i, inferInstanceAs (IsOpenImmersion (j' ≫ cover)), ?_, hEt, ?_⟩
  · exact ⟨t, by change cover (j' t) = x; rw [ht, hp]⟩
  · rw [hBase]
    exact hPull

end WP.AlgebraicGeometry
