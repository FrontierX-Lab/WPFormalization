import Papers.WP.Proof.AlgebraicGeometry.ActualComplexUltrafilterIntersection

/-! Limit of complex rational points on every proper complex scheme, in any affine chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Ultra

open Filter _root_.Topology

local notation:max "pt " R:max => Spec (CommRingCat.of R)

variable {I : Type} (l : Ultrafilter I) {X W Y : Scheme.{0}} (p : X ⟶ pt ℂ)

local notation "V" => (finite l : Type)
local notation "F" => FieldOf l

theorem choose_affine [CompactSpace X] (a : I → Rational p) :
    ∃ (T : Scheme.{0}) (_ : IsAffine T) (j : T ⟶ X) (_ : IsOpenImmersion j)
      (b : I → Rational (j ≫ p)), ∀ᶠ i in (l : Filter I), (b i).val ≫ j = (a i).val := by
  classical
  let A := X.affineCover.finiteSubcover
  have hc (i : I) : ∃ j : A.I₀, ∃ b : Rational (A.f j ≫ p), b.val ≫ A.f j = (a i).val := by
    obtain ⟨j,z,hz⟩ := A.exists_eq ((a i).val (IsLocalRing.closedPoint ℂ))
    have h : Set.range (a i).val ⊆ Set.range (A.f j) := by
      rintro _ ⟨t,rfl⟩
      rw [Subsingleton.elim t (IsLocalRing.closedPoint ℂ)]
      exact ⟨z,hz⟩
    have he := IsOpenImmersion.lift_fac _ _ h
    exact ⟨j,⟨IsOpenImmersion.lift (A.f j) (a i).val h,by
      rw [← Category.assoc,he]; exact (a i).property⟩,he⟩
  obtain ⟨j,hj⟩ := frequently_exists.mp ((Eventually.of_forall
    (f := (l : Filter I)) hc).frequently)
  have hb := Ultrafilter.frequently_iff_eventually.mp hj
  obtain ⟨_,b₀,_⟩ := hb.exists
  let _ : Nonempty (Rational (A.f j ≫ p)) := ⟨b₀⟩
  let _ : IsAffine (A.X j) := by dsimp [A]; infer_instance
  exact ⟨_,inferInstance,A.f j,inferInstance,fun i => Classical.epsilon
    (fun b : Rational (A.f j ≫ p) => b.val ≫ A.f j = (a i).val),
    hb.mono fun _ h => Classical.epsilon_spec h⟩

theorem limit [hp : IsProper p] (a : I → Rational p) :
    ∃ t : Rational p, ∀ (T : Scheme.{0}) [IsAffine T] (u : T ⟶ X) [IsOpenImmersion u]
      (v : Point T), v ≫ u = t.val → ∃ b : I → Rational (u ≫ p),
        PointLimit (fun i => (b i).val) (l : Filter I) v ∧
        ∀ᶠ i in (l : Filter I), (b i).val ≫ u = (a i).val := by
  let _ : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  obtain ⟨W,hW,j,hj,c,hc⟩ := choose_affine l p a
  let x := generic l (j ≫ p) c
  have hx := generic_ground l (j ≫ p) c
  let Q : ValuativeCommSq p := {
    R := V
    «K» := F
    i₁ := x ≫ j
    i₂ := Spec.algebraMap ℂ V
    commSq := ⟨by rw [Category.assoc,show x ≫ _ = _ from hx]; exact (inclusion_ground l).symm⟩ }
  have hval := hp
  rw [IsProper.eq_valuativeCriterion] at hval
  have hv : ValuativeCriterion p := hval.1.1.1
  obtain ⟨y,hy,hy'⟩ := (hv.existence Q).exists_lift
  have he : inclusion l ≫ y = x ≫ j := hy
  have he' : y ≫ p = Spec.algebraMap ℂ V := hy'
  refine ⟨special l p y he',?_⟩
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
  obtain ⟨d,e,hd,he₁,he₂⟩ := represent_intersection l p j u x _ hm hx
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
