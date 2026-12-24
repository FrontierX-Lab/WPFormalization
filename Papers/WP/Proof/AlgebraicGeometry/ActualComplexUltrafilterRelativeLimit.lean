import Papers.WP.Proof.AlgebraicGeometry.ActualComplexUltrafilterOverLimit

/-! A convergent family of base points lifts to a convergent subfamily for proper maps. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Ultra

open Filter _root_.Topology

local notation:max "pt " R:max => Spec (CommRingCat.of R)

variable {I : Type} (l : Ultrafilter I) {X W Y : Scheme.{0}} (f : X ⟶ Y) [hp : IsProper f]

local notation "V" => (finite l : Type)
local notation "F" => FieldOf l

variable [IsAffine Y] (q : Y ⟶ pt ℂ) [LocallyOfFiniteType q]
local notation "p" => f ≫ q

theorem relative_limit (a : I → Rational (p)) (v₀ : Point Y)
    (h : PointLimit (fun i => (a i).val ≫ f) (l : Filter I) v₀) :
    ∃ t : Rational (p), t.val ≫ f = v₀ ∧ ∀ (T : Scheme.{0}) [IsAffine T]
      (u : T ⟶ X) [IsOpenImmersion u] (v : Point T), v ≫ u = t.val →
      ∃ b : I → Rational (u ≫ p), PointLimit (fun i => (b i).val) (l : Filter I) v ∧
        ∀ᶠ i in (l : Filter I), (b i).val ≫ u = (a i).val := by
  let _ : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  obtain ⟨W,hW,j,hj,c,hc⟩ := choose_affine l (p) a
  let x := generic l (j ≫ p) c
  have hx := generic_ground l (j ≫ p) c
  let d₀ : I → Rational q := fun i => ⟨(c i).val ≫ j ≫ f, by
    rw [Category.assoc,Category.assoc]; exact (c i).property⟩
  have hh : PointLimit (fun i => (d₀ i).val) (l : Filter I) v₀ := by
    intro r
    apply (h r).congr'
    filter_upwards [hc] with i hi
    dsimp only [d₀]
    rw [← hi,Category.assoc]
  obtain ⟨z,hz,hr₀,hi₀⟩ := over_limit l q d₀ v₀ hh
  have hs₀ : (x ≫ j) ≫ f = inclusion l ≫ z := by
    rw [hi₀,Category.assoc]
    apply read_injective
    unfold x generic
    rw [read_comp,read_write,read_write]
    exact (sample_comp l (fun i => (c i).val) (j ≫ f)).symm
  let Q : ValuativeCommSq f := {
    R := V
    «K» := F
    i₁ := x ≫ j
    i₂ := z
    commSq := ⟨hs₀⟩ }
  have hval := hp
  rw [IsProper.eq_valuativeCriterion] at hval
  have hv : ValuativeCriterion f := hval.1.1.1
  obtain ⟨y,hy,hy'⟩ := (hv.existence Q).exists_lift
  have he : inclusion l ≫ y = x ≫ j := hy
  have he₀ : y ≫ f = z := hy'
  have he' : y ≫ p = Spec.algebraMap ℂ V := by rw [← Category.assoc,he₀,hz]
  refine ⟨special l (p) y he',?_,?_⟩
  · change (residue l ≫ y) ≫ f = _
    rw [Category.assoc,he₀,hr₀]
  intro T _ u _ v ht
  have hh : residue l (IsLocalRing.closedPoint ℂ) = IsLocalRing.closedPoint V := by
    let _ : IsLocalHom (CommRingCat.ofHom (standard l)).hom :=
      .of_surjective _ (fun z => ⟨constant l z,standard_const l z⟩)
    exact Spec_closedPoint (f := CommRingCat.ofHom (standard l))
  have hr : Set.range y ⊆ Set.range u := by
    rintro _ ⟨z,rfl⟩
    apply ((IsLocalRing.specializes_closedPoint z).map y.continuous).mem_open
      u.isOpenEmbedding.isOpen_range
    rw [← hh,← Scheme.Hom.comp_apply]
    exact ⟨v (IsLocalRing.closedPoint ℂ),congrArg (fun w : pt ℂ ⟶ X =>
      w (IsLocalRing.closedPoint ℂ)) ht⟩
  let b := IsOpenImmersion.lift u y hr
  have hb : b ≫ u = y := IsOpenImmersion.lift_fac u y hr
  have hs : b ≫ u ≫ p = Spec.algebraMap ℂ V := by rw [← Category.assoc,hb,he']
  have hm : x ≫ j = (inclusion l ≫ b) ≫ u := by rw [Category.assoc,hb,he]
  obtain ⟨d,e,hd,he₁,he₂⟩ := represent_intersection l (p) j u x _ hm hx
  have ht' : v = (special l (u ≫ p) b hs).val := by
    apply (cancel_mono u).mp
    change v ≫ u = (residue l ≫ b) ≫ u
    rw [Category.assoc,hb]
    exact ht
  have hdc : d =ᶠ[(l : Filter I)] c := by
    apply sample_injective
    rw [hd]
    exact read_write _
  refine ⟨e,ht'.symm ▸ specializes l _ b hs e he₁,?_⟩
  filter_upwards [hdc,hc] with i hi hi'
  rw [← he₂,hi,hi']

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Ultra
