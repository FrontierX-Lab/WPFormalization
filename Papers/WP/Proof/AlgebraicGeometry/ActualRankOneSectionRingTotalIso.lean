import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionProjInheritedNaturality
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneSectionRingIsomorphism
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneGluedLineCoordinates
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneCoordinatesSubcover
import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiGluedLinePullbackComposition
import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionRingSchemeIso

/-! An actual isomorphism of total schemes and the associated isomorphism
of rank-one sheaves act on the original graded section rings. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace WP.AlgebraicGeometry

variable {X Y : Scheme.{0}} {M : X.Modules} {N : Y.Modules}
  {ι κ : Type} (O : ι → X.Opens)
  (F : ∀ i, M.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))
  (P : κ → Y.Opens)
  (G : ∀ i, N.over (P i) ≅ SheafOfModules.unit (Y.ringCatSheaf.over (P i)))
  (f : Y ⟶ X) (b : (Scheme.Modules.pullback f).obj M ≅ N)
  (hO : iSup O = ⊤) (hP : iSup P = ⊤)

private abbrev coeff {Z : Scheme.{0}} {J : Type} {L : Z.Modules} (A : J → Z.Opens)
    (B : ∀ i, L.over (A i) ≅ SheafOfModules.unit (Z.ringCatSheaf.over (A i)))
    (i j : J) : Γ(Z, A i ⊓ A j) := actualOpenFrameTransition A B i j

private abbrev sourceRing := actualZariskiLineSectionRing O (coeff O F)
private abbrev targetRing := actualZariskiLineSectionRing P (coeff P G)
private abbrev preimages (i : ι) := f ⁻¹ᵁ O i
private abbrev preimageCoeffs := actualZariskiGluedLine_restrictTransition O (coeff O F) f
private abbrev preimageLine := actualZariskiGluedLine (preimages O f) (preimageCoeffs O F f)

private abbrev ringRes {Z : Scheme.{0}} {U V : Z.Opens} (h : V ≤ U) :=
  (Z.presheaf.map (homOfLE h).op).hom

private theorem restrict_app {U V : X.Opens} (h : V ≤ U) (t : Γ(X, U)) :
    ringRes (f.preimage_mono h) (f.app U t) = f.app V (ringRes h t) :=
  (ConcreteCategory.congr_hom (f.naturality (homOfLE h).op) t).symm

private theorem preimageDiagonal (i : ι) :
    ringRes (show preimages O f i ≤ preimages O f i ⊓ preimages O f i from
      le_inf le_rfl le_rfl) (preimageCoeffs O F f i i) = 1 := by
  let h : O i ≤ O i ⊓ O i := le_inf le_rfl le_rfl
  change ringRes (f.preimage_mono h) (f.app (O i ⊓ O i) (coeff O F i i)) = 1
  rw [restrict_app f h, actualOpenFrameTransition_diagonal O F i, map_one]

private theorem preimageCocycle (i j k : ι) :
    let T := preimages O f i ⊓ (preimages O f j ⊓ preimages O f k)
    ringRes (show T ≤ preimages O f i ⊓ preimages O f j from
        le_inf inf_le_left (inf_le_right.trans inf_le_left)) (preimageCoeffs O F f i j) *
      ringRes (show T ≤ preimages O f j ⊓ preimages O f k from inf_le_right)
        (preimageCoeffs O F f j k) =
      ringRes (show T ≤ preimages O f i ⊓ preimages O f k from
        le_inf inf_le_left (inf_le_right.trans inf_le_right)) (preimageCoeffs O F f i k) := by
  let T := O i ⊓ (O j ⊓ O k)
  let hij : T ≤ O i ⊓ O j := le_inf inf_le_left (inf_le_right.trans inf_le_left)
  let hjk : T ≤ O j ⊓ O k := inf_le_right
  let hik : T ≤ O i ⊓ O k := le_inf inf_le_left (inf_le_right.trans inf_le_right)
  change ringRes (f.preimage_mono hij) (f.app (O i ⊓ O j) (coeff O F i j)) *
      ringRes (f.preimage_mono hjk) (f.app (O j ⊓ O k) (coeff O F j k)) =
    ringRes (f.preimage_mono hik) (f.app (O i ⊓ O k) (coeff O F i k))
  rw [restrict_app f hij, restrict_app f hjk, restrict_app f hik, ← (f.app T).hom.map_mul]
  exact congrArg ((f.app T).hom) (actualOpenFrameTransition_cocycle O F i j k inf_le_left
    (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right))

private theorem preimageCover (h : iSup O = ⊤) : iSup (preimages O f) = ⊤ := by
  apply eq_top_iff.mpr
  intro y _
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (show f y ∈ iSup O from h ▸ Opens.mem_top (f y))
  exact Opens.mem_iSup.mpr ⟨i, hi⟩

private def preimageLineIso : N ≅ preimageLine O F f :=
  b.symm ≪≫ (Scheme.Modules.pullback f).mapIso (actualRankOneCoordinatesIso O F hO) ≪≫
    actualZariskiGluedLine_pullbackIso O (coeff O F)
      (actualOpenFrameTransition_diagonal O F)
      (fun i j k => actualOpenFrameTransition_cocycle O F i j k inf_le_left
        (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right)) f hO

/-- The actual pullback frame of the original rank-one sheaf on the
genuine inverse image open, transported through the given module isomorphism. -/
def actualRankOneFrame_pullback (i : ι) : N.over (preimages O f i) ≅
    SheafOfModules.unit (Y.ringCatSheaf.over (preimages O f i)) :=
  actualRankOneFrameOfGluedLineIso (preimages O f) (preimageCoeffs O F f)
    (preimageDiagonal O F f) (preimageCocycle O F f) (preimageLineIso O F f b hO) i

/-- The extracted actual pullback frames have exactly the pullbacks of
the genuine original overlap coefficients. -/
theorem actualRankOneFrame_pullback_transition :
    coeff (preimages O f) (actualRankOneFrame_pullback O F f b hO) = preimageCoeffs O F f :=
  actualRankOneFrameOfGluedLineIso_transition (preimages O f) (preimageCoeffs O F f)
    (preimageDiagonal O F f) (preimageCocycle O F f) (preimageLineIso O F f b hO)

private theorem preimageLineIso_subcover {σ : Type} (r : σ → ι)
    (cover : (⨆ j, O (r j)) = ⊤) :
    preimageLineIso O F f b hO ≪≫
      actualZariskiGluedLine_subcoverIso (preimages O f) (preimageCoeffs O F f)
        (preimageDiagonal O F f) (preimageCocycle O F f) r (preimageCover (O ∘ r) f cover) =
    preimageLineIso (O ∘ r) (fun j => F (r j)) f b cover := by
  apply Iso.ext
  simp only [preimageLineIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
  change b.inv ≫ (Scheme.Modules.pullback f).map (actualRankOneCoordinatesIso O F hO).hom ≫
      actualZariskiGluedLine_pullbackHom O (coeff O F) f ≫
      actualZariskiGluedLine_subcoverHom (preimages O f) (preimageCoeffs O F f) r =
    b.inv ≫ (Scheme.Modules.pullback f).map
      (actualRankOneCoordinatesIso (O ∘ r) (fun j => F (r j)) cover).hom ≫
      actualZariskiGluedLine_pullbackHom (O ∘ r) (coeff (O ∘ r) (fun j => F (r j))) f
  rw [← actualZariskiGluedLine_pullbackHom_subcover O (coeff O F) f r,
    ← Functor.map_comp_assoc]
  have hc := congrArg Iso.hom (actualRankOneCoordinatesIso_subcover O r F hO cover)
  change (actualRankOneCoordinatesIso O F hO).hom ≫
    actualZariskiGluedLine_subcoverHom O (coeff O F) r = _ at hc
  exact congrArg (fun k => b.inv ≫ (Scheme.Modules.pullback f).map k ≫
    actualZariskiGluedLine_pullbackHom (O ∘ r) (coeff (O ∘ r) (fun j => F (r j))) f) hc

/-- The actual pulled frame of a retained chart is independent of which
covering family containing that original chart is used for reconstruction. -/
theorem actualRankOneFrame_pullback_subcover {σ : Type} (r : σ → ι)
    (cover : (⨆ j, O (r j)) = ⊤) (j : σ) :
    actualRankOneFrame_pullback (O ∘ r) (fun j => F (r j)) f b cover j =
      actualRankOneFrame_pullback O F f b hO (r j) := by
  unfold actualRankOneFrame_pullback
  rw [← preimageLineIso_subcover O F f b hO r cover]
  exact actualRankOneFrameOfGluedLineIso_subcover (preimages O f) (preimageCoeffs O F f)
    (preimageDiagonal O F f) (preimageCocycle O F f) (preimageLineIso O F f b hO)
    r (preimageCover (O ∘ r) f cover) j

section IteratedPullback

variable {Z : Scheme.{0}} {L : Z.Modules}
  (g : Z ⟶ Y) (c : (Scheme.Modules.pullback g).obj N ≅ L)

private abbrev pullbackCoefficients {W : Scheme.{0}} {J : Type} (A : J → W.Opens)
    (k : Z ⟶ W) (v : ∀ i j, Γ(W, A i ⊓ A j)) :=
  actualZariskiGluedLine_restrictTransition A v k

private theorem pullbackHom_congr {J : Type} (A : J → Y.Opens)
    {v w : ∀ i j, Γ(Y, A i ⊓ A j)} (h : v = w) :
    (Scheme.Modules.pullback g).map (eqToHom (congrArg (actualZariskiGluedLine A) h)) ≫
        actualZariskiGluedLine_pullbackHom A w g =
      actualZariskiGluedLine_pullbackHom A v g ≫ eqToHom
        (congrArg (actualZariskiGluedLine (preimages A g))
          (congrArg (pullbackCoefficients A g) h)) := by
  subst w
  change (Scheme.Modules.pullback g).map (𝟙 _) ≫ _ = _ ≫ 𝟙 _
  rw [(Scheme.Modules.pullback g).map_id, Category.id_comp, Category.comp_id]

private abbrev pulledCoeffEquality :=
  actualRankOneFrame_pullback_transition O F f b hO

private abbrev iteratedCoeffEquality :=
  congrArg (pullbackCoefficients (preimages O f) g) (pulledCoeffEquality O F f b hO)

private abbrev compositeIdentification :=
  ((Scheme.Modules.pullbackComp g f).app M).symm ≪≫
    (Scheme.Modules.pullback g).mapIso b ≪≫ c

set_option maxHeartbeats 550000 in
-- The coordinate map after the first pullback is exactly its normalized glued map.
private theorem preimageLineIso_comp :
    preimageLineIso (preimages O f) (actualRankOneFrame_pullback O F f b hO) g c
        (preimageCover O f hO) ≪≫
      eqToIso (congrArg (actualZariskiGluedLine (preimages O (g ≫ f)))
        (iteratedCoeffEquality O F f b hO g)) =
    preimageLineIso O F (g ≫ f) (compositeIdentification f b g c) hO := by
  let A := preimages O f
  let F' := actualRankOneFrame_pullback O F f b hO
  let E := actualRankOneCoordinatesIso O F hO
  let E' := actualRankOneCoordinatesIso A F' (preimageCover O f hO)
  let T := Scheme.Modules.pullback g
  let V := Scheme.Modules.pullback f
  let W := Scheme.Modules.pullback (g ≫ f)
  let α := Scheme.Modules.pullbackComp g f
  let j := eqToHom (congrArg (actualZariskiGluedLine A) (pulledCoeffEquality O F f b hO))
  let j' := eqToHom (congrArg (actualZariskiGluedLine (preimages O (g ≫ f)))
    (iteratedCoeffEquality O F f b hO g))
  let ℓ := preimageLineIso O F f b hO
  have hE : E'.hom ≫ j = ℓ.hom :=
    congrArg Iso.hom (actualRankOneCoordinatesIso_ofGluedLineIso A (preimageCoeffs O F f)
      (preimageDiagonal O F f) (preimageCocycle O F f) ℓ (preimageCover O f hO))
  have hj : T.map j ≫ actualZariskiGluedLine_pullbackHom A (preimageCoeffs O F f) g =
      actualZariskiGluedLine_pullbackHom A (coeff A F') g ≫ j' :=
    pullbackHom_congr g A (pulledCoeffEquality O F f b hO)
  have hα : T.map (V.map E.hom) ≫ α.hom.app (actualZariskiGluedLine O (coeff O F)) =
        α.hom.app M ≫ W.map E.hom :=
    α.hom.naturality E.hom
  apply Iso.ext
  change (c.inv ≫ T.map E'.hom ≫
      actualZariskiGluedLine_pullbackHom A (coeff A F') g) ≫ j' =
    (c.inv ≫ T.map b.inv ≫ α.hom.app M) ≫ W.map E.hom ≫
      actualZariskiGluedLine_pullbackHom O (coeff O F) (g ≫ f)
  simp only [Category.assoc]
  rw [← hj, ← Functor.map_comp_assoc, hE,
    actualZariskiGluedLine_pullbackHom_comp O (coeff O F) f g, ← reassoc_of% hα]
  have hcancel := Iso.hom_inv_id_assoc (α.app (actualZariskiGluedLine O (coeff O F)))
    (T.map (actualZariskiGluedLine_pullbackHom O (coeff O F) f) ≫
      actualZariskiGluedLine_pullbackHom A (preimageCoeffs O F f) g)
  change α.hom.app (actualZariskiGluedLine O (coeff O F)) ≫
      α.inv.app (actualZariskiGluedLine O (coeff O F)) ≫
        T.map (actualZariskiGluedLine_pullbackHom O (coeff O F) f) ≫
          actualZariskiGluedLine_pullbackHom A (preimageCoeffs O F f) g = _ at hcancel
  rw [hcancel]
  change c.inv ≫ T.map (b.inv ≫ V.map E.hom ≫
      actualZariskiGluedLine_pullbackHom O (coeff O F) f) ≫
      actualZariskiGluedLine_pullbackHom A (preimageCoeffs O F f) g = _
  simp only [Functor.map_comp, Category.assoc]

/-- The normalized actual pullback frames compose on the very same
inverse image opens for arbitrary scheme maps and module identifications. -/
theorem actualRankOneFrame_pullback_comp (i : ι) :
    actualRankOneFrame_pullback (preimages O f) (actualRankOneFrame_pullback O F f b hO)
        g c (preimageCover O f hO) i =
    actualRankOneFrame_pullback O F (g ≫ f) (compositeIdentification f b g c) hO i := by
  let A := preimages O f
  let F' := actualRankOneFrame_pullback O F f b hO
  let a := preimageLineIso A F' g c (preimageCover O f hO)
  unfold actualRankOneFrame_pullback
  rw [← preimageLineIso_comp O F f b hO g c]
  symm
  exact actualRankOneFrameOfGluedLineIso_congr (preimages O (g ≫ f)) (preimageCoeffs A F' g)
    (preimageDiagonal A F' g) (preimageCocycle A F' g) a (preimageCoeffs O F (g ≫ f))
    (iteratedCoeffEquality O F f b hO g) (preimageDiagonal O F (g ≫ f))
    (preimageCocycle O F (g ≫ f)) i

end IteratedPullback

private def ringCongr {Z : Scheme.{0}} {J : Type} {A : J → Z.Opens}
    {u v : ∀ i j, Γ(Z, A i ⊓ A j)} (h : u = v) :
    actualZariskiLineSectionRing A u ≃+* actualZariskiLineSectionRing A v := by
  subst v
  exact RingEquiv.refl _

private theorem ringCongr_mem_grade {Z : Scheme.{0}} {J : Type} {A : J → Z.Opens}
    {u v : ∀ i j, Γ(Z, A i ⊓ A j)} (h : u = v) (d : ℕ)
    (x : actualZariskiLineSectionRing A u) :
    ringCongr h x ∈ actualZariskiLineSectionRing_grade A v d ↔
      x ∈ actualZariskiLineSectionRing_grade A u d := by
  subst v
  rfl

private theorem ringCongr_structureMap {Z : Scheme.{0}} {J : Type} {A : J → Z.Opens}
    {u v : ∀ i j, Γ(Z, A i ⊓ A j)} (h : u = v) (a : Γ(Z, ⊤)) :
    ringCongr h (actualZariskiLineSectionRing_structureMap A u a) =
      actualZariskiLineSectionRing_structureMap A v a := by
  subst v
  rfl

private abbrev preimageRing :=
  actualZariskiLineSectionRing (preimages O f) (preimageCoeffs O F f)

/-- The actual section ring of the inherited frame coefficients agrees
with any actual frame atlas of the specified pulled-back module. -/
def actualRankOneSectionRing_reframePullback : preimageRing O F f ≃+* targetRing P G :=
  (ringCongr (actualRankOneFrame_pullback_transition O F f b hO).symm).trans
    (actualRankOneSectionRing_isoOfSheafIso (preimages O f)
      (actualRankOneFrame_pullback O F f b hO) P G (Iso.refl N)
      (preimageCover O f hO) hP).toRingEquiv

/-- Reframing the actual pullback detects exactly the original degree. -/
theorem actualRankOneSectionRing_reframePullback_mem_grade (d : ℕ) (x : preimageRing O F f) :
    actualRankOneSectionRing_reframePullback O F P G f b hO hP x ∈
        actualZariskiLineSectionRing_grade P (coeff P G) d ↔
      x ∈ actualZariskiLineSectionRing_grade (preimages O f) (preimageCoeffs O F f) d := by
  let h := (actualRankOneFrame_pullback_transition O F f b hO).symm
  exact (actualRankOneSectionRing_isoOfSheafIso_mem_grade
      (preimages O f) (actualRankOneFrame_pullback O F f b hO) P G (Iso.refl N)
      (preimageCover O f hO) hP d (ringCongr h x)).trans (ringCongr_mem_grade h d x)

/-- Reframing the actual pullback on the same total scheme preserves
its structural functions in the actual section ring. -/
theorem actualRankOneSectionRing_reframePullback_structureMap (a : Γ(Y, ⊤)) :
    actualRankOneSectionRing_reframePullback O F P G f b hO hP
        (actualZariskiLineSectionRing_structureMap (preimages O f) (preimageCoeffs O F f) a) =
      actualZariskiLineSectionRing_structureMap P (coeff P G) a := by
  let h := (actualRankOneFrame_pullback_transition O F f b hO).symm
  let e := actualRankOneSectionRing_isoOfSheafIso (preimages O f)
    (actualRankOneFrame_pullback O F f b hO) P G (Iso.refl N) (preimageCover O f hO) hP
  change e (ringCongr h (_ : preimageRing O F f)) = _
  rw [ringCongr_structureMap]
  exact e.commutes a

section ProjectiveReframe

private theorem rawCongr_comparison {Z : Scheme.{0}} {ι : Type} {W : ι → Z.Opens}
    {u v : ∀ i j, Γ(Z, W i ⊓ W j)} (h : u = v)
    (hu : ∀ i j, IsUnit (u i j)) (hv : ∀ i j, IsUnit (v i j))
    (hU : actualZariskiLineSectionProj_hasPositiveCover W u)
    (hV : actualZariskiLineSectionProj_hasPositiveCover W v) :
    actualZariskiLineSectionProj_comparison W u hu hU ≫
      (projectiveIsoOfDegreeAgreement (ringCongr h) (ringCongr_mem_grade h)).hom =
    actualZariskiLineSectionProj_comparison W v hv hV := by
  subst v
  change actualZariskiLineSectionProj_comparison W u hu hU ≫
    (projectiveIsoOfDegreeAgreement (RingEquiv.refl _) (fun _ _ => Iff.rfl)).hom = _
  rw [projectiveIsoOfDegreeAgreement_refl, Iso.refl_hom, Category.comp_id]

private theorem inheritedTransitionUnit (i j : ι) : IsUnit (preimageCoeffs O F f i j) :=
  (actualOpenFrameTransition O F i j).isUnit.map (f.app (O i ⊓ O j)).hom

set_option maxHeartbeats 950000 in
-- The two original target frames compare in the same pulled-back module.
/-- On the actual pulled curve, the inherited and independently chosen
frame comparisons give the same map into the original section Proj. -/
theorem actualRankOneSectionProj_comparison_reframePullback
    (hI : actualZariskiLineSectionProj_hasPositiveCover (preimages O f) (preimageCoeffs O F f))
    (hP' : actualZariskiLineSectionProj_hasPositiveCover P (coeff P G)) :
    actualZariskiLineSectionProj_comparison P (coeff P G)
        (fun i j => (actualOpenFrameTransition P G i j).isUnit) hP' ≫
      (projectiveIsoOfDegreeAgreement (actualRankOneSectionRing_reframePullback O F P G f b hO hP)
        (actualRankOneSectionRing_reframePullback_mem_grade O F P G f b hO hP)).inv =
    actualZariskiLineSectionProj_comparison (preimages O f) (preimageCoeffs O F f)
      (inheritedTransitionUnit O F f) hI := by
  let W := preimages O f
  let V := actualRankOneFrame_pullback O F f b hO
  let h := (actualRankOneFrame_pullback_transition O F f b hO).symm
  let E := actualRankOneSectionRing_isoOfSheafIso W V P G (Iso.refl N)
    (preimageCover O f hO) hP
  let hE := actualRankOneSectionRing_isoOfSheafIso_mem_grade W V P G (Iso.refl N)
    (preimageCover O f hO) hP
  let I := projectiveIsoOfDegreeAgreement (ringCongr h) (ringCongr_mem_grade h)
  let J := projectiveIsoOfDegreeAgreement E.toRingEquiv hE
  let K := projectiveIsoOfDegreeAgreement
    (actualRankOneSectionRing_reframePullback O F P G f b hO hP)
    (actualRankOneSectionRing_reframePullback_mem_grade O F P G f b hO hP)
  let hV : actualZariskiLineSectionProj_hasPositiveCover W (coeff W V) := h ▸ hI
  let C := actualZariskiLineSectionProj_comparison W (preimageCoeffs O F f)
    (inheritedTransitionUnit O F f) hI
  let D := actualZariskiLineSectionProj_comparison W (coeff W V)
    (fun i j => (actualOpenFrameTransition W V i j).isUnit) hV
  let L := actualZariskiLineSectionProj_comparison P (coeff P G)
    (fun i j => (actualOpenFrameTransition P G i j).isUnit) hP'
  have h₀ : C ≫ I.hom = D := rawCongr_comparison h _ _ hI hV
  have h₁ : L ≫ J.inv = D :=
    actualRankOneSectionProj_comparison_isoOfSheafIso W V P G (Iso.refl N)
      (preimageCover O f hO) hP hV hP'
  have hK : K = I ≪≫ J :=
    projectiveIsoOfDegreeAgreement_trans (ringCongr h) E.toRingEquiv
      (ringCongr_mem_grade h) hE
  change L ≫ K.inv = C
  rw [hK, Iso.trans_inv, ← Category.assoc, h₁, ← h₀, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

end ProjectiveReframe

variable [IsIso f]

/-- The actual total-scheme isomorphism and the isomorphism of the pulled-back
line induce an isomorphism of the actual section rings on the chosen atlases. -/
def actualRankOneSectionRing_isoOfTotalIso : sourceRing O F ≃+* targetRing P G :=
  (actualZariskiLineSectionRing_pullbackIso O (coeff O F) f).trans
    (actualRankOneSectionRing_reframePullback O F P G f b hO hP)

/-- The comparison along the actual isomorphism of total schemes preserves
the homogeneous section degrees of the original rank-one sheaves. -/
theorem actualRankOneSectionRing_isoOfTotalIso_mem_grade (d : ℕ) (x : sourceRing O F) :
    actualRankOneSectionRing_isoOfTotalIso O F P G f b hO hP x ∈
        actualZariskiLineSectionRing_grade P (coeff P G) d ↔
      x ∈ actualZariskiLineSectionRing_grade O (coeff O F) d :=
  (actualRankOneSectionRing_reframePullback_mem_grade O F P G f b hO hP d
    (actualZariskiLineSectionRing_pullbackIso O (coeff O F) f x)).trans
    (actualZariskiLineSectionRing_pullbackIso_mem_grade O (coeff O F) f d x)

/-- On degree-zero structural sections the total comparison is precisely
pullback on the original total schemes. -/
theorem actualRankOneSectionRing_isoOfTotalIso_structureMap (a : Γ(X, ⊤)) :
    actualRankOneSectionRing_isoOfTotalIso O F P G f b hO hP
        (actualZariskiLineSectionRing_structureMap O (coeff O F) a) =
      actualZariskiLineSectionRing_structureMap P (coeff P G) (f.appTop a) := by
  change actualRankOneSectionRing_reframePullback O F P G f b hO hP
    (actualZariskiLineSectionRing_pullbackIso O (coeff O F) f
      (actualZariskiLineSectionRing_structureMap O (coeff O F) a)) = _
  rw [actualZariskiLineSectionRing_pullbackIso_structureMap]
  exact actualRankOneSectionRing_reframePullback_structureMap O F P G f b hO hP (f.appTop a)

section ProjectiveTotalIso

private theorem inheritedPullbackIrrelevant :
    HomogeneousIdeal.irrelevant (actualZariskiLineSectionRing_grade
        (preimages O f) (preimageCoeffs O F f)) ≤
      (HomogeneousIdeal.irrelevant (actualZariskiLineSectionRing_grade O (coeff O F))).map
        (actualZariskiLineSectionRing_gradedPullback O (coeff O F) f) := by
  apply toIdeal_le_toIdeal_iff.mp
  rw [HomogeneousIdeal.toIdeal_map, HomogeneousIdeal.toIdeal_irrelevant_le]
  intro d hd y hy
  let E := actualZariskiLineSectionRing_pullbackIso O (coeff O F) f
  let x := E.symm y
  have hey : E x = y := E.apply_symm_apply y
  have hx : x ∈ actualZariskiLineSectionRing_grade O (coeff O F) d :=
    (actualZariskiLineSectionRing_pullbackIso_mem_grade O (coeff O F) f d x).mp
      (by change E x ∈ _; rw [hey]; exact hy)
  have hm := Ideal.mem_map_of_mem
    (actualZariskiLineSectionRing_gradedPullback O (coeff O F) f).toRingHom
    (HomogeneousIdeal.mem_irrelevant_of_mem _ hd hx)
  change E x ∈ _ at hm
  rwa [hey] at hm

set_option maxHeartbeats 950000 in
-- Reframing the inherited local coordinates does not change their actual Proj evaluation.
/-- The actual section Proj evaluations commute under an original
isomorphism of total schemes with their original rank-one lines. -/
theorem actualRankOneSectionProj_comparison_isoOfTotalIso
    (hC : actualZariskiLineSectionProj_hasPositiveCover O (coeff O F))
    (hD : actualZariskiLineSectionProj_hasPositiveCover P (coeff P G)) :
    actualZariskiLineSectionProj_comparison P (coeff P G)
        (fun i j => (actualOpenFrameTransition P G i j).isUnit) hD ≫
      (projectiveIsoOfDegreeAgreement (actualRankOneSectionRing_isoOfTotalIso O F P G f b hO hP)
        (actualRankOneSectionRing_isoOfTotalIso_mem_grade O F P G f b hO hP)).inv =
    f ≫ actualZariskiLineSectionProj_comparison O (coeff O F)
      (fun i j => (actualOpenFrameTransition O F i j).isUnit) hC := by
  let E := actualZariskiLineSectionRing_pullbackIso O (coeff O F) f
  let J := projectiveIsoOfDegreeAgreement E
    (actualZariskiLineSectionRing_pullbackIso_mem_grade O (coeff O F) f)
  let I := projectiveIsoOfDegreeAgreement
    (actualRankOneSectionRing_reframePullback O F P G f b hO hP)
    (actualRankOneSectionRing_reframePullback_mem_grade O F P G f b hO hP)
  let K := projectiveIsoOfDegreeAgreement (actualRankOneSectionRing_isoOfTotalIso O F P G f b hO hP)
    (actualRankOneSectionRing_isoOfTotalIso_mem_grade O F P G f b hO hP)
  have hK : K = J ≪≫ I :=
    projectiveIsoOfDegreeAgreement_trans E
      (actualRankOneSectionRing_reframePullback O F P G f b hO hP)
      (actualZariskiLineSectionRing_pullbackIso_mem_grade O (coeff O F) f)
      (actualRankOneSectionRing_reframePullback_mem_grade O F P G f b hO hP)
  let hI := actualZariskiLineSectionProj_hasPositiveCover_pullback O (coeff O F) f hC
  have hR := actualRankOneSectionProj_comparison_reframePullback O F P G f b hO hP hI hD
  change actualZariskiLineSectionProj_comparison P (coeff P G) _ hD ≫ K.inv = _
  rw [hK, Iso.trans_inv, ← Category.assoc, hR]
  exact actualZariskiLineSectionProj_comparison_pullback O (coeff O F) f
    (inheritedPullbackIrrelevant O F f) (fun i j => (actualOpenFrameTransition O F i j).isUnit) hC

end ProjectiveTotalIso

end WP.AlgebraicGeometry
