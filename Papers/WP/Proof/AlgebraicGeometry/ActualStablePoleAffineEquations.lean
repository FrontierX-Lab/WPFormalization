import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedCartierIdeal
import Papers.WP.Proof.AlgebraicGeometry.ActualExclusivePrincipalPoleCover
import Papers.WP.Proof.AlgebraicGeometry.ActualAffinePrincipalIdealComap
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineSectionScalarChange

/-! Affine equations of auxiliary smooth points on an original prestable family. -/

noncomputable section

namespace WP.AlgebraicGeometry.MarkedCurves

section PrestablePoleChart

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct
open WP.Geometry.SectionConormal WP.Geometry.Prestable WP.Geometry.OriginalMarkedCartier

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {g n : ℕ}

set_option maxHeartbeats 850000 in
-- Base change the affine chart and the augmentation to the same original field fibre.
private theorem poleChartDimension (ε : A →ₐ[R] R)
    (F : PointedPrestableFamily (Spec (CommRingCat.of R)) g n)
    (u : Spec (CommRingCat.of A) ⟶ F.curve) [IsOpenImmersion u] {d : ℕ}
    [Algebra.IsStandardSmoothOfRelativeDimension d R A] (x : PrimeSpectrum R)
    (hp : u ≫ F.projection = Spec.map (CommRingCat.ofHom (algebraMap R A))) :
    d = 1 := by
  let K := x.asIdeal.ResidueField
  let B := K ⊗[R] A
  let p := F.projection
  let y : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R) :=
    Spec.map (CommRingCat.ofHom (algebraMap R K))
  let α : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of A) :=
    Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : A →ₐ[R] B).toRingHom)
  let β : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of K) :=
    Spec.map (CommRingCat.ofHom (algebraMap K B))
  have hP : IsPullback α β (u ≫ p) y := by
    rw [hp]
    exact (isPullback_SpecMap_of_isPushout _ _ _ _
      (CommRingCat.isPushout_tensorProduct R K A)).flip
  let Y := pullback p y
  let v : Spec (CommRingCat.of B) ⟶ Y :=
    pullback.lift (α ≫ u) β (by rw [Category.assoc]; exact hP.w)
  have hv₁ : v ≫ pullback.fst p y = α ≫ u := pullback.lift_fst _ _ _
  have hv₂ : v ≫ pullback.snd p y = β := pullback.lift_snd _ _ _
  have hOpen : IsOpenImmersion v := by
    have hv : IsPullback α v u (pullback.fst p y) :=
      IsPullback.of_bot (hv₂.symm ▸ hP) hv₁.symm (IsPullback.of_hasPullback p y)
    exact MorphismProperty.of_isPullback (P := @IsOpenImmersion) hv inferInstance
  let η := baseChangedAugmentation (T := K) ε
  let t := Spec.map (CommRingCat.ofHom η.toRingHom)
  have ht₂ : t ≫ β = 𝟙 _ := by
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    exact η.commutes z
  have hclosed : IsClosed ({v (t (IsLocalRing.closedPoint K))} : Set Y) := by
    let s := t ≫ v
    let r := pullback.snd p y
    let : IsProper r := (F.geometricFibres K y).proper
    have hs : s ≫ r = 𝟙 _ := by
      change (t ≫ v) ≫ pullback.snd p y = _
      rw [Category.assoc, hv₂, ht₂]
    let : IsClosedImmersion (s ≫ r) := by rw [hs]; infer_instance
    let : IsClosedImmersion s := IsClosedImmersion.of_comp s r
    have hc := s.isClosedEmbedding.isClosed_range
    have he : Set.range s = {v (t (IsLocalRing.closedPoint K))} := by
      change Set.range (t ≫ v) = _
      ext z
      simp only [Scheme.Hom.comp_apply, Set.mem_range, Set.mem_singleton_iff]
      constructor
      · rintro ⟨a, rfl⟩
        exact congrArg (fun z => v (t z)) (Subsingleton.elim a (IsLocalRing.closedPoint K))
      · rintro rfl
        exact ⟨IsLocalRing.closedPoint K, rfl⟩
    exact he ▸ hc
  have hconnected : ConnectedSpace Y :=
    F.connected.geometrically_connectedSpace _ _ _ (IsPullback.of_hasPullback p y)
  have hd : topologicalKrullDim Y = 1 := (F.geometricFibres K y).dimension
  have hB : ringKrullDim B ≤ 1 := by
    rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    exact v.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans hd.le
  have hle := affineMarkedFibre_relativeDimension_le_one (n := d) η hB
  have hne : d ≠ 0 := by
    intro h
    subst d
    exact nonDiscrete_openMarkedCurve v.isOpenEmbedding (t (IsLocalRing.closedPoint K)) hclosed hd
      (affineSmoothFibre_discrete_of_relativeDimension_zero (K := K) (B := B))
  omega

set_option maxHeartbeats 1250000 in
-- Transport the actual ring kernel across the Cartesian open chart and the affine isomorphism.
private theorem poleChartGenerator {S X : Scheme.{0}} (s : S ⟶ X) [IsClosedImmersion s]
    (x : S) (V : S.Opens) (hV : IsAffineOpen V) (hx : x ∈ V)
    {B : CommRingCat.{0}} (u : Spec B ⟶ X) [IsOpenImmersion u]
    (τ : B ⟶ Γ(S, V)) (H : IsPullback (Spec.map τ) hV.fromSpec u s)
    (a : B) (ha : RingHom.ker τ.hom = Ideal.span {a}) :
    ∃ (U : X.affineOpens) (t : Γ(X, U.val)), s x ∈ U.val ∧ s.ker.ideal U = Ideal.span {t} := by
  let W : (Spec B).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  let U : X.affineOpens := ⟨u ''ᵁ W.val, W.2.image_of_isOpenImmersion _⟩
  let e₀ := (u.appIso W.val).commRingCatIsoToRingEquiv
  let e₁ := (Scheme.ΓSpecIso B).commRingCatIsoToRingEquiv
  let e := e₀.trans e₁
  let I := s.ker.ideal U
  have hChart := Scheme.ker_ideal_of_isPullback_of_isOpenImmersion s (Spec.map τ) hV.fromSpec u H W
  have hKer := specMap_kernel_top B (Γ(S, V)) τ
  rw [ha] at hKer
  have hI : I = (Ideal.span {a}).comap e.toRingHom := by
    ext r
    change r ∈ I ↔ e₁ (e₀ r) ∈ Ideal.span {a}
    have hr := SetLike.ext_iff.mp (hChart.symm.trans hKer) (e₀ r)
    change e₀.symm (e₀ r) ∈ I ↔ e₁ (e₀ r) ∈ Ideal.span {a} at hr
    rwa [RingEquiv.symm_apply_apply] at hr
  refine ⟨U, e.symm a, ?_, hI.trans (span_comap_equiv e a)⟩
  obtain ⟨t, ht⟩ := hV.range_fromSpec.symm ▸ (show x ∈ (V : Set S) from hx)
  change s x ∈ u ''ᵁ ⊤
  rw [Scheme.Hom.image_top_eq_opensRange]
  exact ⟨Spec.map τ t, (congrArg (fun a : Spec Γ(S, V) ⟶ X => a t) H.w).trans
    (congrArg s ht)⟩

set_option maxHeartbeats 2800000 in
-- Identify the smooth affine chart, its augmentation and its localized Cartesian square.
/-- The original smooth section is principal on an affine chart at its closed value.
Only connectedness and dimension one of the actual geometric fibres enter the dimension test. -/
theorem actualPrestableSmoothPole_principal [IsLocalRing R]
    (F : PointedPrestableFamily (Spec (CommRingCat.of R)) g n)
    (s : Spec (CommRingCat.of R) ⟶ F.curve) [IsClosedImmersion s]
    (hs : s ≫ F.projection = 𝟙 _) (N : SmoothSectionNeighbourhood F.projection s) :
    ∃ (U : F.curve.affineOpens) (t : Γ(F.curve, U.val)),
      s (IsLocalRing.closedPoint R) ∈ U.val ∧ s.ker.ideal U = Ideal.span {t} := by
  let S := Spec (CommRingCat.of R)
  let x := IsLocalRing.closedPoint R
  let p := F.projection
  let q := N.j ≫ p
  let : Smooth q := N.smooth
  have hNx : q (N.sectionLift x) = x :=
    congrArg (fun a : S ⟶ S => a x) (show N.sectionLift ≫ q = 𝟙 S by
      rw [← Category.assoc, N.factor]
      exact hs)
  obtain ⟨U, hU, V, hV, hxV, hVU, hstd⟩ :=
    (Smooth.iff_forall_exists_isStandardSmooth q).mp inferInstance (N.sectionLift x)
  have hxU : x ∈ U := by
    have h := hVU hxV
    change q (N.sectionLift x) ∈ U at h
    rwa [hNx] at h
  let T := Γ(S, U)
  let A := Γ(N.U, V)
  let j := hU.fromSpec
  let u := hV.fromSpec ≫ N.j
  let φ := q.appLE U V hVU
  let : Algebra T A := φ.hom.toAlgebra
  let : Algebra.IsStandardSmooth T A := hstd
  let : IsOpenImmersion N.j := N.open_j
  let hu : IsOpenImmersion u := inferInstanceAs (IsOpenImmersion (hV.fromSpec ≫ N.j))
  have hφ : u ≫ p = Spec.map φ ≫ j := by
    rw [IsAffineOpen.SpecMap_appLE_fromSpec]
    exact Category.assoc _ _ _
  have hrange : Set.range (j ≫ s) ⊆ Set.range u := by
    rintro _ ⟨z, rfl⟩
    have hz : N.sectionLift (j z) ∈ (V : Set _) :=
      (IsLocalRing.specializes_closedPoint (j z)).mem_open (N.sectionLift ⁻¹ᵁ V).isOpen hxV
    obtain ⟨w, hw⟩ := hV.range_fromSpec.symm ▸ hz
    refine ⟨w, ?_⟩
    change N.j (hV.fromSpec w) = s (j z)
    rw [hw]
    exact congrArg (fun m : S ⟶ F.curve => m (j z)) N.factor
  let l := IsOpenImmersion.lift u (j ≫ s) hrange
  have hl : l ≫ u = j ≫ s := IsOpenImmersion.lift_fac _ _ _
  have hbase : l ≫ Spec.map φ = 𝟙 (Spec T) := by
    apply (cancel_mono j).mp
    rw [Category.assoc, ← hφ, ← Category.assoc, hl, Category.assoc, hs,
      Category.comp_id, Category.id_comp]
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective l
  have hψb : φ ≫ ψ = 𝟙 T := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_id T, hψ]
    exact hbase
  let ε : A →ₐ[T] T := {
    ψ.hom with
    commutes' y := congrArg (fun m : T ⟶ T => m y) hψb }
  let G := cartesianPrestableFamily F j
  let v : Spec A ⟶ G.curve := pullback.lift u (Spec.map φ) hφ
  have hv₀ : v ≫ pullback.fst p j = u := pullback.lift_fst _ _ _
  have hv₁ : v ≫ pullback.snd p j = Spec.map φ := pullback.lift_snd _ _ _
  let : IsOpenImmersion (v ≫ pullback.fst p j) := hv₀.symm ▸ hu
  let : IsOpenImmersion v := IsOpenImmersion.of_comp v (pullback.fst p j)
  let x₀ := hU.isoSpec.hom ⟨x, hxU⟩
  obtain ⟨_, _, _, _, ⟨P⟩⟩ := Algebra.IsStandardSmooth.out (R := T) (S := A)
  let : Algebra.IsStandardSmoothOfRelativeDimension P.dimension T A :=
    P.isStandardSmoothOfRelativeDimension rfl
  have hDim := poleChartDimension (d := P.dimension) ε G v x₀ hv₁
  let : Algebra.IsStandardSmoothOfRelativeDimension 1 T A :=
    hDim ▸ P.isStandardSmoothOfRelativeDimension rfl
  obtain ⟨d, _, τ, hτ, a, hKer, _⟩ :=
    actualStandardSmoothLineMarkedIdeal_regularPrincipal_over_any_base ε
  let B := Localization.Away d
  let i := Spec.map (CommRingCat.ofHom (algebraMap A B))
  let Q := Spec.map (CommRingCat.ofHom τ.toRingHom)
  let b := CommRingCat.ofHom (algebraMap T B)
  let : IsOpenImmersion i := IsOpenImmersion.of_isLocalization d
  have hGround : b ≫ CommRingCat.ofHom τ.toRingHom = 𝟙 T :=
    CommRingCat.hom_ext (RingHom.ext τ.commutes)
  have hi : i ≫ Spec.map φ = Spec.map b := by
    rw [← Spec.map_comp]
    rfl
  have hQ : Q ≫ i = Spec.map ψ := by
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext hτ))
  have hPr : (i ≫ u) ≫ p = Spec.map b ≫ j := by
    rw [Category.assoc, hφ, ← Category.assoc, hi]
  have hM : Q ≫ (i ≫ u) = j ≫ s := by rw [← Category.assoc, hQ, hψ, hl]
  have hSec : Q ≫ Spec.map b = 𝟙 _ := by
    rw [← Spec.map_comp, hGround]
    exact Spec.map_id T
  exact poleChartGenerator s x U hU hxU (i ≫ u) (CommRingCat.ofHom τ.toRingHom)
    (BaseChange.sectionChart_isPullback p s hs (Spec.map b) Q hSec j (i ≫ u) hPr hM) a hKer

end PrestablePoleChart

section PrestableAuxiliaryPoleCover

/-! Affine equations for auxiliary smooth points of the prestable family. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open _root_.AlgebraicGeometry CategoryTheory
open WP.Geometry.Prestable

variable {R : Type} [CommRing R] {g n r : ℕ}
  (F : PointedPrestableFamily (Spec (CommRingCat.of R)) g n)
  (s : Fin r → (Spec (CommRingCat.of R) ⟶ F.curve))
  (hs : ∀ i, s i ≫ F.projection = 𝟙 _)

include hs in
theorem actualPrestableAuxiliaryPole_closed (i : Fin r) : IsClosedImmersion (s i) := by
  let : IsProper F.projection := F.proper
  let : IsClosedImmersion (s i ≫ F.projection) := by
    rw [hs]
    infer_instance
  exact IsClosedImmersion.of_comp (s i) F.projection

/-- The exclusive opens are affine in the same original total curve. Every chart
meeting the complement's boundary carries the actual principal ideal of one section. -/
theorem exists_actualPrestableAuxiliaryPoleCover [IsLocalRing R]
    (hsep : Pairwise fun i j => Disjoint (Set.range (s i)) (Set.range (s j)))
    (hsm : ∀ i, Nonempty (SmoothSectionNeighbourhood F.projection (s i))) :
    letI : ∀ i, IsClosedImmersion (s i) := actualPrestableAuxiliaryPole_closed F s hs
    let X := F.curve
    let B := actualExclusivePoleComplement s
    ∃ (m : ℕ) (U : Fin m → X.Opens) (t : ∀ i, Γ(X, U i)) (hAff : ∀ i, IsAffineOpen (U i)),
      iSup U = ⊤ ∧ (∀ i j, i ≠ j → U i ⊓ U j ≤ B) ∧
      (∀ i, X.basicOpen (t i) = U i ⊓ B) ∧
      ∀ i, t i = 1 ∨ ∃ k, (s k).ker.ideal ⟨U i, hAff i⟩ = Ideal.span {t i} := by
  let : IsProper F.projection := F.proper
  let : CompactSpace F.curve :=
    QuasiCompact.compactSpace_of_compactSpace F.projection
  let : ∀ i, IsClosedImmersion (s i) := actualPrestableAuxiliaryPole_closed F s hs
  refine exists_actualExclusivePrincipalPoleCover s hsep ?_
  intro i
  obtain ⟨N⟩ := hsm i
  exact actualPrestableSmoothPole_principal F (s i) (hs i) N

end PrestableAuxiliaryPoleCover

section PrincipalIdealOnAffineOpens

/-! Pullback of an actual principal ideal on affine opens of two arbitrary schemes. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open _root_.AlgebraicGeometry CategoryTheory
open WP.Geometry.OriginalMarkedCartier

variable {X Y : Scheme.{0}}

/-- A principal ideal on the image of an affine chart is detected by its generator
on the affine source, using the actual chart restriction of that same generator. -/
theorem actualAffinePrincipalIdeal_on_image (I : X.IdealSheafData) [IsAffine Y] (j : Y ⟶ X)
    [IsOpenImmersion j] (U : X.Opens) (hU : IsAffineOpen U)
    (he : U = j ''ᵁ (⊤ : Y.Opens)) (e : ⊤ ≤ j ⁻¹ᵁ U) (t : Γ(X, U)) :
    (I.comap j).ideal ⟨⊤, isAffineOpen_top _⟩ = Ideal.span {j.appLE U ⊤ e t} ↔
      I.ideal ⟨U, hU⟩ = Ideal.span {t} := by
  subst U
  let E := (j.appIso ⊤).symm.commRingCatIsoToRingEquiv
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, ← j.appIso_hom']
  have h := span_comap_equiv E t
  change (Ideal.span {t}).comap (j.appIso ⊤).inv.hom = Ideal.span {(j.appIso ⊤).hom t} at h
  rw [← h]
  exact (Ideal.comap_injective_of_surjective (j.appIso ⊤).inv.hom E.surjective).eq_iff

private theorem on_open (I : X.IdealSheafData) (U : X.Opens) (hU : IsAffineOpen U)
    (t : Γ(X, U)) :
    letI : IsAffine U.toScheme := hU
    (I.comap U.ι).ideal ⟨⊤, isAffineOpen_top _⟩ = Ideal.span {U.topIso.inv t} ↔
      I.ideal ⟨U, hU⟩ = Ideal.span {t} := by
  let : IsAffine U.toScheme := hU
  have e : U.ι.appLE U ⊤ (by simp) = U.topIso.inv := by
    rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
    congr
  rw [← e]
  exact actualAffinePrincipalIdeal_on_image I U.ι U hU
    (U.ι.image_top_eq_opensRange.trans U.opensRange_ι).symm _ t

set_option maxHeartbeats 900000 in
-- Compare the section rings of the two open subschemes through both top isomorphisms.
/-- Pull back a principal ideal to any smaller affine open over the original affine chart.
The generator is the literal image under the scheme morphism's section map. -/
theorem actualAffinePrincipalIdeal_comap_appLE (f : Y ⟶ X) (I : X.IdealSheafData)
    {U : X.Opens} {V : Y.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (i : V ≤ f ⁻¹ᵁ U) (t : Γ(X, U)) (ht : I.ideal ⟨U, hU⟩ = Ideal.span {t}) :
    (I.comap f).ideal ⟨V, hV⟩ = Ideal.span {f.appLE U V i t} := by
  let : IsAffine U.toScheme := hU
  let : IsAffine V.toScheme := hV
  have h₀ := (on_open I U hU t).mpr ht
  have h₁ := affinePrincipalIdeal_comap_top (f.resLE U V i) (I.comap U.ι) (U.topIso.inv t) h₀
  rw [← Scheme.IdealSheafData.comap_comp, Scheme.Hom.resLE_comp_ι,
    Scheme.IdealSheafData.comap_comp] at h₁
  apply (on_open (I.comap f) V hV _).mp
  have ha : (f.resLE U V i).appTop (U.topIso.inv t) = V.topIso.inv (f.appLE U V i t) := by
    rw [Scheme.Hom.appTop, Scheme.Hom.resLE_app_top, CommRingCat.comp_apply,
      Iso.inv_hom_id_apply, CommRingCat.comp_apply]
  rwa [ha] at h₁

end PrincipalIdealOnAffineOpens

section PulledMarkAffineResidues

/-! Residues on any affine subopen of a fibre through an actual marked section. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.CurveGenus

variable {K : Type} [Field K] {X Y S : Scheme.{0}}

private theorem constants_surjective_on_field_open (V : (Spec (CommRingCat.of K)).Opens) :
    Function.Surjective (affineGroundConstants (𝟙 (Spec (CommRingCat.of K))) V) := by
  let : Subsingleton ↥(Spec (CommRingCat.of K)) :=
    PrimeSpectrum.subsingleton_iff_isField_of_isReduced.mpr (Field.toIsField K)
  by_cases h : IsLocalRing.closedPoint K ∈ V
  · have he : V = ⊤ := top_unique fun x _ => Subsingleton.elim (IsLocalRing.closedPoint K) x ▸ h
    subst V
    have htop : affineGroundConstants (𝟙 (Spec (CommRingCat.of K))) ⊤ =
        (Scheme.ΓSpecIso (CommRingCat.of K)).inv := by
      let f := 𝟙 (Spec (CommRingCat.of K))
      have ha : f.appLE ⊤ ⊤ (by simp) = f.appTop := f.appLE_eq_app
      exact (congrArg ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ ·) ha).trans
        (Category.comp_id _)
    rw [htop]
    exact (ConcreteCategory.bijective_of_isIso _).surjective
  · have he : V = ⊥ := by
      apply bot_unique
      intro x hx
      exact (h (Subsingleton.elim x (IsLocalRing.closedPoint K) ▸ hx)).elim
    subst V
    exact fun _ => ⟨0, Subsingleton.elim _ _⟩

/-- The quotient by a genuine rational point on any affine open is generated by
the ground scalars, also when the open misses the point altogether. -/
theorem actualFieldMark_affineResidues
    (p : Y ⟶ Spec (CommRingCat.of K)) (s : Spec (CommRingCat.of K) ⟶ Y)
    [IsClosedImmersion s] (hs : s ≫ p = 𝟙 _) {V : Y.Opens} (hV : IsAffineOpen V)
    (t : Γ(Y, V)) (ht : s.ker.ideal ⟨V, hV⟩ = Ideal.span {t}) (y : Γ(Y, V)) :
    ∃ c : K, t ∣ y - affineGroundConstants p V c := by
  have hc : affineGroundConstants p V ≫ s.app V =
      affineGroundConstants (𝟙 (Spec (CommRingCat.of K))) (s ⁻¹ᵁ V) := by
    rw [s.app_eq_appLE]
    simp only [affineGroundConstants, Category.assoc, Scheme.Hom.appLE_comp_appLE, hs]
  obtain ⟨c, he⟩ := constants_surjective_on_field_open (s ⁻¹ᵁ V) (s.app V y)
  refine ⟨c, ?_⟩
  rw [← Ideal.mem_span_singleton, ← ht, Scheme.Hom.ker_apply, RingHom.mem_ker]
  change s.app V (y - affineGroundConstants p V c) = 0
  rw [map_sub, sub_eq_zero]
  exact he.symm.trans (ConcreteCategory.congr_hom hc c).symm

set_option maxHeartbeats 1100000 in
-- Pull the actual section ideal through the Cartesian square before restricting the equation.
/-- The original affine equation remains a parameter for computing scalar residues
on every smaller affine open lying over that chart in the actual field fibre. -/
theorem actualPulledPrincipalMark_affineResidues
    (p : Y ⟶ Spec (CommRingCat.of K)) (s : S ⟶ X) [IsClosedImmersion s]
    (b : Spec (CommRingCat.of K) ⟶ S) (f : Y ⟶ X)
    (τ : Spec (CommRingCat.of K) ⟶ Y) (hτ : τ ≫ p = 𝟙 _)
    (H : IsPullback b τ s f)
    {U : X.Opens} {V : Y.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (i : V ≤ f ⁻¹ᵁ U) (t : Γ(X, U)) (ht : s.ker.ideal ⟨U, hU⟩ = Ideal.span {t})
    (y : Γ(Y, V)) : ∃ c : K, f.appLE U V i t ∣ y - affineGroundConstants p V c := by
  let : IsClosedImmersion τ := MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    H inferInstance
  have hc : τ.ker = s.ker.comap f := by
    rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion, ← H.flip.isoPullback_hom_fst,
      Scheme.Hom.ker_comp_of_isIso]
  refine actualFieldMark_affineResidues p τ hτ hV _ ?_ y
  rw [hc]
  exact actualAffinePrincipalIdeal_comap_appLE f s.ker hU hV i t ht

end PulledMarkAffineResidues

end WP.AlgebraicGeometry.MarkedCurves
