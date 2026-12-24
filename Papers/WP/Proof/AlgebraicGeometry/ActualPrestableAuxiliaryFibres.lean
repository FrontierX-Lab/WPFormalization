import Papers.WP.Proof.AlgebraicGeometry.ActualPrestableModelConstructibleStratum

/-! Prestable genus loci at arbitrary image points of the coefficient stage. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.PrestableLog.Auxiliary

open TopologicalSpace Topology WP.AlgebraicGeometry.CurveGenus

private theorem actualScalarModel_fieldFibreIso {S T X Y : Scheme.{0}}
    (f : X ⟶ T) (q : T ⟶ S) (p : Y ⟶ S)
    (E : X ≅ pullback q p) (hE : E.hom ≫ pullback.fst _ _ = f)
    {K : Type} [Field K] (v : Spec (CommRingCat.of K) ⟶ T) :
    ∃ e : pullback f v ≅ pullback p (v ≫ q), e.hom ≫ pullback.snd _ _ = pullback.snd f v := by
  let E' := E ≪≫ pullbackSymmetry q p
  have hE' : E'.hom ≫ pullback.snd p q = f := by simpa [E'] using hE
  let e' := asIso (pullback.map f v (pullback.snd p q) v E'.hom (𝟙 _) (𝟙 _)
    (by simpa only [Category.comp_id] using hE'.symm) (by simp))
  have he' : e'.hom ≫ pullback.snd (pullback.snd p q) v = pullback.snd f v := by
    simp [e', pullback.map]
  exact ⟨e' ≪≫ iteratedPullbackIso p q v, by simp only [Iso.trans_hom, Category.assoc,
    iteratedPullbackIso_snd, he']⟩

private theorem exists_actualScalarModel_fieldPointLift {S T : Scheme.{0}}
    (q : T ⟶ S) {K : Type} [Field K] (y : Spec (CommRingCat.of K) ⟶ S)
    (hy : y (IsLocalRing.closedPoint K) ∈ Set.range q) :
    ∃ (L : Type) (hL : Field L),
      letI := hL
      ∃ (a : Spec (CommRingCat.of L) ⟶ T) (b : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K)),
        a ≫ q = b ≫ y := by
  obtain ⟨x, hx⟩ := hy
  obtain ⟨z, _, _⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := q) (g := y) x (IsLocalRing.closedPoint K) hx
  let Z := pullback q y
  let v := Z.fromSpecResidueField z
  refine ⟨Z.residueField z, inferInstance, v ≫ pullback.fst q y, v ≫ pullback.snd q y, ?_⟩
  simp only [Category.assoc, pullback.condition]

set_option maxHeartbeats 1000000 in
-- The proof checks actual Cartesian maps and native H¹ under field extension.
theorem actualPrestableScalarModel_prestableFieldFibre_at_image
    {S T Y : Scheme.{0}} {g n : ℕ} (F : PointedPrestableFamily T g n)
    (q : T ⟶ S) (p : Y ⟶ S) [IsProper p] (hp : HasActualNodalFieldFibres p)
    (E : F.curve ≅ pullback q p)
    (hE : E.hom ≫ pullback.fst _ _ = F.projection)
    {K : Type} [Field K] (y : Spec (CommRingCat.of K) ⟶ S)
    (hy : y (IsLocalRing.closedPoint K) ∈ Set.range q) :
    ConnectedSpace ↥(pullback p y) ∧ Nonempty (PrestableFieldFibre (pullback.snd p y) g) := by
  obtain ⟨L, hL, a, b, hab⟩ := exists_actualScalarModel_fieldPointLift q y hy
  let : Field L := hL
  obtain ⟨u, hr⟩ := actualScalarModel_fieldFibreIso F.projection q p E hE a
  let u' := u ≪≫ pullback.congrHom rfl hab
  have hOver : u'.hom ≫ pullback.snd p (b ≫ y) = pullback.snd F.projection a := by
    simp [u', pullback.congrHom, hr]
  have hF : PrestableFieldFibre (pullback.snd p (b ≫ y)) g :=
    prestableFieldFibre_of_iso (F.geometricFibres L a) u'.symm (by
      change u'.inv ≫ pullback.snd F.projection a = _
      rw [← hOver, u'.inv_hom_id_assoc])
  let : GeometricallyConnected F.projection := F.connected
  let hConn : ConnectedSpace ↥(pullback F.projection a) :=
    pullback_of_geometrically GeometricallyConnected.geometrically_connectedSpace L a
  let : ConnectedSpace ↥(pullback p (b ≫ y)) := u'.hom.homeomorph.connectedSpace_iff.mp hConn
  let bRing : CommRingCat.of K ⟶ CommRingCat.of L := Spec.preimage b
  let : Algebra K L := bRing.hom.toAlgebra
  have hb : Spec.map (CommRingCat.ofHom (algebraMap K L)) = b := by
    rw [RingHom.algebraMap_toAlgebra]
    exact Spec.map_preimage b
  let f := actualFibreFieldProjection (L := L) p y
  have hs : Surjective (Spec.map (CommRingCat.ofHom (algebraMap K L))) :=
    ⟨fun w => ⟨IsLocalRing.closedPoint L, Subsingleton.elim _ w⟩⟩
  let : Surjective f :=
    MorphismProperty.of_isPullback (actualFibreFieldProjection_isPullback (L := L) p y).flip hs
  let : ConnectedSpace ↥(pullback p (Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ y)) :=
    hb.symm ▸ (inferInstance : ConnectedSpace ↥(pullback p (b ≫ y)))
  let hConn' : ConnectedSpace ↥(pullback p y) := f.surjective.connectedSpace f.continuous
  let : ConnectedSpace ↥(pullback p y) := hConn'
  have hF'' : PrestableFieldFibre (pullback.snd p
      (Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ y)) g := hb.symm ▸ hF
  let hH1 := actualProperFibreGenusData_fieldChange (L := L) p y
  exact ⟨hConn', ⟨{
    proper := inferInstance
    dimension := actualProperNodalFieldFibre_dimension_eq_one p hp y
    constants := actualProperFibreConstants_of_fieldChange (L := L) p y hF''.constants
    finiteH1 := hH1.1.mp hF''.finiteH1
    genus := hH1.2.symm.trans hF''.genus
    nodal := hp K y }⟩⟩

private abbrev S (A : Type) [CommRing A] := Spec (CommRingCat.of A)

variable {A : Type} [CommRing A] {X : Scheme.{0}}

variable {A : Type} [CommRing A] {X : Scheme.{0}}

def actualPrestableModelFieldLocus (p : X ⟶ S A) (g : ℕ) : Set (PrimeSpectrum A) :=
  {x | ∀ (E : Type) [Field E] (z : S E ⟶ S A), z (IsLocalRing.closedPoint E) = x →
    Nonempty (PrestableFieldFibre (pullback.snd p z) g)}

private theorem actualFieldPoint_lift_to_quotient {E : Type} [Field E]
    (x : PrimeSpectrum A) (z : S E ⟶ S A)
    (h : z (IsLocalRing.closedPoint E) ∈ PrimeSpectrum.zeroLocus (x.asIdeal : Set A)) :
    ∃ w : S E ⟶ S (A ⧸ x.asIdeal),
      w ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk x.asIdeal)) = z := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective z
  have hKer : ∀ a ∈ x.asIdeal, φ.hom a = 0 := by
    intro a ha
    have H := (PrimeSpectrum.mem_zeroLocus _ _).mp h ha
    change φ.hom a ∈ IsLocalRing.maximalIdeal E at H
    rw [IsLocalRing.maximalIdeal_eq_bot] at H
    exact H
  let r := Ideal.Quotient.lift x.asIdeal φ.hom hKer
  refine ⟨Spec.map (CommRingCat.ofHom r), ?_⟩
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  rfl

set_option maxHeartbeats 1850000 in
-- Compare the actual geometric generic point of the prime closure with its original image.
private theorem exists_prestableOnPrimeClosure
    [IsNoetherianRing A] {T : Scheme.{0}} {g n : ℕ}
    (b : S A ⟶ S ℂ) (F : PointedPrestableFamily T g n)
    (q : T ⟶ S A) (p : X ⟶ S A) [IsProper p] [Flat p] (hp : HasActualNodalFieldFibres p)
    (e : F.curve ≅ pullback q p) (he : e.hom ≫ pullback.fst _ _ = F.projection)
    (m : S A ⟶ X) (hm : m ≫ p = 𝟙 _) (x : PrimeSpectrum A) (hx : x ∈ Set.range q) :
    let π := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk x.asIdeal))
    ∃ W : (S (A ⧸ x.asIdeal)).Opens, (⊥ : PrimeSpectrum (A ⧸ x.asIdeal)) ∈ W ∧
      ∀ (E : Type) [Field E] (w : S E ⟶ S (A ⧸ x.asIdeal)),
        w (IsLocalRing.closedPoint E) ∈ W →
          Nonempty (PrestableFieldFibre (pullback.snd p (w ≫ π)) g) := by
  let I := x.asIdeal
  let : I.IsPrime := x.isPrime
  let B := A ⧸ I
  let k := I.ResidueField
  let L := AlgebraicClosure k
  let π := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  let l := Spec.algebraMap B L
  let p' := pullback.fst π p
  let : IsProper p' := inferInstanceAs (IsProper (pullback.fst π p))
  let : Flat p' := inferInstanceAs (Flat (pullback.fst π p))
  let m' := pullback.lift (𝟙 (S B)) (π ≫ m) (by simp [Category.assoc, hm] :
    𝟙 (S B) ≫ π = (π ≫ m) ≫ p)
  have hm' : m' ≫ p' = 𝟙 _ := pullback.lift_fst _ _ _
  have hi : Function.Injective (algebraMap B L) := by
    rw [IsScalarTower.algebraMap_eq B k L]
    exact (algebraMap k L).injective.comp (IsFractionRing.injective B k)
  have hl : l (IsLocalRing.closedPoint L) = (⊥ : PrimeSpectrum B) := by
    apply PrimeSpectrum.ext
    change Ideal.comap (algebraMap B L) (IsLocalRing.maximalIdeal L) = ⊥
    rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.comap_bot_of_injective _ hi]
  have hπ : π (⊥ : PrimeSpectrum B) = x := by
    apply PrimeSpectrum.ext
    change Ideal.comap (Ideal.Quotient.mk I) ⊥ = I
    rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
  have hy : (l ≫ π) (IsLocalRing.closedPoint L) ∈ Set.range q := by
    change π (l (IsLocalRing.closedPoint L)) ∈ _
    rwa [hl, hπ]
  let H {E : Type} [Field E] (w : S E ⟶ S B) :=
    (IsPullback.of_hasPullback p' w).paste_horiz (IsPullback.of_hasPullback π p).flip
  obtain ⟨G⟩ := (actualPrestableScalarModel_prestableFieldFibre_at_image F q p hp e he
    (l ≫ π) hy).2
  let G' : PrestableFieldFibre (pullback.snd p' l) g :=
    prestableFieldFibre_of_iso G (H l).isoPullback (H l).isoPullback_hom_snd
  let G'' : PrestableFieldFibre (pullback.fst l p') g :=
    prestableFieldFibre_of_iso G' (pullbackSymmetry l p') (pullbackSymmetry_hom_comp_snd _ _)
  obtain ⟨W, hW, hG⟩ := exists_actualProperFlatMarkedGeneric_prestableOpen
    B k L (π ≫ b) p' (actualNodalFieldFibres_pullback_fst p π hp) m' hm' G''
  exact ⟨W, hW, fun E _ w hw => ⟨prestableFieldFibre_of_iso (hG E w hw).some
    (H w).isoPullback.symm (H w).isoPullback_inv_snd⟩⟩

theorem exists_prestable_stratum
    [IsNoetherianRing A] {T : Scheme.{0}} {g n : ℕ}
    (b : S A ⟶ S ℂ) (F : PointedPrestableFamily T g n)
    (q : T ⟶ S A) (p : X ⟶ S A) [IsProper p] [Flat p] (hp : HasActualNodalFieldFibres p)
    (e : F.curve ≅ pullback q p) (he : e.hom ≫ pullback.fst _ _ = F.projection)
    (m : S A ⟶ X) (hm : m ≫ p = 𝟙 _) (x : PrimeSpectrum A) (hx : x ∈ Set.range q) :
    ∃ W : Set (PrimeSpectrum A), IsConstructible W ∧ x ∈ W ∧
      W ⊆ actualPrestableModelFieldLocus p g := by
  let I := x.asIdeal
  let B := A ⧸ I
  let π := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  obtain ⟨V, hV, good⟩ := exists_prestableOnPrimeClosure b F q p hp e he m hm x hx
  obtain ⟨_, ⟨d, rfl⟩, hd, hSub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hV V.isOpen
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective d
  have hNZ : a ∉ I := by
    intro h
    apply (PrimeSpectrum.mem_basicOpen _ _).mp hd
    exact ha.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr h)
  let W := PrimeSpectrum.zeroLocus (I : Set A) ∩ (PrimeSpectrum.basicOpen a : Set _)
  have hCW : IsConstructible W := by
    apply IsConstructible.inter _ (PrimeSpectrum.isConstructible_basicOpen (f := a))
    rw [← isConstructible_compl]
    exact IsRetrocompact.isConstructible (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl
      (PrimeSpectrum.isRetrocompact_zeroLocus_compl_of_fg (Ideal.fg_of_isNoetherianRing I))
  refine ⟨W, hCW, ⟨(PrimeSpectrum.mem_zeroLocus _ _).mpr (Set.Subset.refl _),
    (PrimeSpectrum.mem_basicOpen _ _).mpr hNZ⟩, ?_⟩
  intro y hy E _ z hz
  subst y
  obtain ⟨w, hw⟩ := actualFieldPoint_lift_to_quotient x z hy.1
  have hMem : w (IsLocalRing.closedPoint E) ∈ V := by
    apply hSub
    rw [← ha]
    change π (w (IsLocalRing.closedPoint E)) ∈ PrimeSpectrum.basicOpen a
    change (w ≫ π) (IsLocalRing.closedPoint E) ∈ _
    rw [hw]
    exact hy.2
  exact hw ▸ good E w hMem

end WP.AlgebraicGeometry.MarkedCurves.PrestableLog.Auxiliary
