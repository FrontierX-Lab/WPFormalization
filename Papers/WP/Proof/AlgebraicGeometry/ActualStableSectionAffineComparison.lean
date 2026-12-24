import Papers.WP.Proof.AlgebraicGeometry.ActualStableSectionDescent

/-! Cartesian comparison of two families with section by a common affine diagram. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

namespace StableCurveWithSection

open StableMarkedFamilyOver

variable {U B : Scheme.{0}} [IsLocallyNoetherian B] {g : ℕ} (s : B ⟶ U)

/-- A family with section, regarded as a test over the specified ground. -/
abbrev asSectionTest (F : StableMarkedCurveFamily B g 0)
    (x : B ⟶ F.prestable.curve) (hx : x ≫ F.prestable.projection = 𝟙 _) :
    StableCurveWithSection U g :=
  ⟨asTest s F, x, hx⟩

/-- The corresponding test on a member of the affine basis. -/
abbrev affineSectionTest (i : B.affineOpens) (F : StableMarkedCurveFamily (Spec Γ(B, i.val)) g 0)
    (x : Spec Γ(B, i.val) ⟶ F.prestable.curve) (hx : x ≫ F.prestable.projection = 𝟙 _) :
    StableCurveWithSection U g :=
  ⟨affineTest s i F, x, hx⟩

omit [IsLocallyNoetherian B] in
private theorem affine_nested {i j : B.affineOpens}
    (a : Spec Γ(B, i.val) ⟶ Spec Γ(B, j.val))
    (ha : a ≫ stableAffineOpenBase j = stableAffineOpenBase i) : i ≤ j := by
  change i.val ≤ j.val
  rw [← i.property.opensRange_fromSpec, ← j.property.opensRange_fromSpec]
  rintro _ ⟨x,rfl⟩
  exact ⟨a x, congrArg (fun b => b x) ha⟩

set_option maxHeartbeats 2400000 in
-- Compare arbitrary arrows on the chosen pullbacks with the actual affine restrictions.
/-- If two objects have the same Cartesian affine restrictions, the objects are
isomorphic via a map above the identity of the test. -/
theorem iso_of_common_affine
    (F G : StableMarkedCurveFamily B g 0)
    (x : B ⟶ F.prestable.curve) (hx : x ≫ F.prestable.projection = 𝟙 _)
    (y : B ⟶ G.prestable.curve) (hy : y ≫ G.prestable.projection = 𝟙 _)
    (H : ∀ i : B.affineOpens, StableMarkedCurveFamily (Spec Γ(B, i.val)) g 0)
    (z : ∀ i, Spec Γ(B, i.val) ⟶ (H i).prestable.curve)
    (hz : ∀ i, z i ≫ (H i).prestable.projection = 𝟙 _)
    (a : ∀ i, affineSectionTest s i (H i) (z i) (hz i) ⟶ asSectionTest s F x hx)
    (b : ∀ i, affineSectionTest s i (H i) (z i) (hz i) ⟶ asSectionTest s G y hy)
    (ha : ∀ i, (a i).val.baseMap = stableAffineOpenBase i)
    (hb : ∀ i, (b i).val.baseMap = stableAffineOpenBase i)
    (htrans : ∀ i j : B.affineOpens, i ≤ j →
      ∃ k : affineSectionTest s i (H i) (z i) (hz i) ⟶ affineSectionTest s j (H j) (z j) (hz j),
        k ≫ a j = a i ∧ k ≫ b j = b i) :
    ∃ e : asSectionTest s F x hx ≅ asSectionTest s G y hy,
      e.hom.val.baseMap = 𝟙 B ∧ ∀ i, a i ≫ e.hom = b i := by
  let X := asSectionTest s F x hx
  let Y := asSectionTest s G y hy
  let Z i := affineSectionTest s i (H i) (z i) (hz i)
  let D := affineBasis B
  let _ (i : D.I₀) : IsLocallyNoetherian (D.X i) :=
    LocallyOfFiniteType.isLocallyNoetherian (D.f i)
  let r (i : D.I₀) := X.pullMap (D.f i)
  have hv (i : D.I₀) : ∃ v : X.pull (D.f i) ⟶ Z i,
      v.val.baseMap = 𝟙 (D.X i) ∧ v ≫ a i = r i :=
    (lift_unique (r i) (a i) (𝟙 (D.X i)) ((Category.id_comp _).trans (ha i))).exists
  choose v hv₁ hv₂ using hv
  let f (i : D.I₀) := v i ≫ b i
  have hf (i : D.I₀) : (f i).val.baseMap = D.f i ≫ 𝟙 B := by
    change (v i).val.baseMap ≫ (b i).val.baseMap = _
    rw [hv₁, hb]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  have agree {i j : D.I₀} (k : X.family.pull (D.f i) ⟶ X.family.pull (D.f j))
      (hk : k ≫ (r j).val = (r i).val) : k ≫ (f j).val = (f i).val := by
    have hle : (i : B.affineOpens) ≤ j :=
      affine_nested k.baseMap (congrArg Arrow.baseMap hk)
    obtain ⟨t,hta,htb⟩ := htrans i j hle
    have hm : Mono (a j).val := by
      have _ : Mono (a j).val.baseMap := by rw [ha]; infer_instance
      exact ⟨fun l p hp => (StableMarkedFamilyOver.lift_unique
        (l ≫ (a j).val) (a j).val l.baseMap rfl).unique ⟨rfl,rfl⟩
          ⟨(cancel_mono (a j).val.baseMap).mp (congrArg Arrow.baseMap hp.symm),hp.symm⟩⟩
    have he : k ≫ (v j).val = (v i).val ≫ t.val := by
      apply (cancel_mono (a j).val).mp
      rw [Category.assoc, Category.assoc, show t.val ≫ (a j).val = (a i).val
        from congrArg Subtype.val hta]
      rw [show (v i).val ≫ (a i).val = (r i).val from congrArg Subtype.val (hv₂ i),
        show (v j).val ≫ (a j).val = (r j).val from congrArg Subtype.val (hv₂ j)]
      exact hk
    change k ≫ (v j).val ≫ (b j).val = (v i).val ≫ (b i).val
    rw [← Category.assoc, he, Category.assoc]
    exact congrArg ((v i).val ≫ ·) (congrArg Subtype.val htb)
  obtain ⟨u,hu,hf'⟩ := glue_arrows (X := X) (Y := Y) D (𝟙 B) f hf agree
  let _ : IsIso u.val.baseMap := by rw [hu]; infer_instance
  let _ : IsIso u := isIso_of_isIso u
  refine ⟨asIso u,hu,fun i => ?_⟩
  let _ : IsIso (v i).val.baseMap := by
    rw [hv₁]
    exact inferInstanceAs (IsIso (𝟙 (D.X i)))
  let _ : IsIso (v i) := isIso_of_isIso (v i)
  apply (cancel_epi (v i)).mp
  rw [← Category.assoc, hv₂]
  exact hf' i

end StableCurveWithSection

end WP.AlgebraicGeometry.MarkedCurves
