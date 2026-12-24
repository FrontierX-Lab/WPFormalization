import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeCanonicalAffineChart
import Papers.WP.Proof.AlgebraicGeometry.ActualOpenFrameRestrictionComparison

/-! An actual frame on a smooth or nodal affine chart transfers to the
literal image open of the original curve. Comparisons on its subopens
use the same maps to the original affine chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.ActualRelativeCanonicalAffineChart

variable {R : Type} [CommRing R] {X : Scheme.{0}} {p : X ⟶ Spec (CommRingCat.of R)} {x : X}
  (K : ActualRelativeCanonicalAffineChart p x) (V : (Spec K.ring).Opens)

private abbrev unit (Y : Scheme.{0}) := SheafOfModules.unit Y.ringCatSheaf

private instance : IsOpenImmersion K.toOriginal := K.toOriginal_isOpenImmersion

/-- The image of the chosen chart frame open inside the original curve. -/
def frameOpen : X.Opens := (V.ι ≫ K.toOriginal).opensRange

/-- The original image open is represented by the exact frame domain. -/
def frameOpenIso : V.toScheme ≅ (K.frameOpen V).toScheme :=
  (V.ι ≫ K.toOriginal).isoOpensRange

/-- The comparison from the original open back to the chosen affine chart. -/
def frameOpenToChart : (K.frameOpen V).toScheme ⟶ Spec K.ring :=
  (K.frameOpenIso V).inv ≫ V.ι

instance frameOpenToChart_isOpenImmersion : IsOpenImmersion (K.frameOpenToChart V) := by
  unfold frameOpenToChart
  infer_instance

@[reassoc, simp] theorem frameOpenToChart_comp :
    K.frameOpenToChart V ≫ K.toOriginal = (K.frameOpen V).ι := by
  simp [frameOpenToChart, frameOpenIso, frameOpen, Category.assoc]

/-- The same line on the original frame image. -/
def framedLine : (K.frameOpen V).toScheme.Modules := K.line.restrict (K.frameOpenToChart V)

/-- The actual selected affine-chart frame, transferred to the original
open by its exact image isomorphism. -/
def framedLineIso (e : K.line.restrict V.ι ≅ unit V.toScheme) :
    K.framedLine V ≅ unit (K.frameOpen V).toScheme :=
  (Scheme.Modules.restrictFunctorComp (K.frameOpenIso V).inv V.ι).app K.line ≪≫
    (Scheme.Modules.restrictFunctor (K.frameOpenIso V).inv).mapIso e ≪≫
    Scheme.Modules.restrictUnitIso (K.frameOpenIso V).inv

/-- A point in the chosen frame domain lands in the literal original open. -/
theorem frameOpen_mem_of_chart_mem {z : Spec K.ring} (hz : z ∈ V) :
    K.toOriginal z ∈ K.frameOpen V := by
  change K.toOriginal z ∈ Set.range (V.ι ≫ K.toOriginal)
  exact ⟨⟨z, hz⟩, rfl⟩

/-- Restrict the image frame further along the real inclusion of an
original subopen into the image open. -/
def framedLineOn {W : X.Opens} (h : W ≤ K.frameOpen V) : W.toScheme.Modules :=
  (K.framedLine V).restrict (X.homOfLE h)

/-- Restricting the selected frame line is exactly restricting the original
chart line along the composed map back to its affine ground. -/
def framedLineOnChartIso {W : X.Opens} (h : W ≤ K.frameOpen V) :
    K.line.restrict (X.homOfLE h ≫ K.frameOpenToChart V) ≅ K.framedLineOn V h :=
  (Scheme.Modules.restrictFunctorComp (X.homOfLE h) (K.frameOpenToChart V)).app K.line

/-- The restricted frame stays normalized on the actual subopen. -/
def framedLineOnIso {W : X.Opens} (h : W ≤ K.frameOpen V)
    (e : K.line.restrict V.ι ≅ unit V.toScheme) :
    K.framedLineOn V h ≅ unit W.toScheme :=
  (Scheme.Modules.restrictFunctor (X.homOfLE h)).mapIso (K.framedLineIso V e) ≪≫
    Scheme.Modules.restrictUnitIso (X.homOfLE h)

/-- The actual chart map of the original subopen factors through its frame
open and gives precisely the original inclusion. -/
@[reassoc, simp] theorem frameSubopenToChart_comp {W : X.Opens} (h : W ≤ K.frameOpen V) :
    X.homOfLE h ≫ K.frameOpenToChart V ≫ K.toOriginal = W.ι := by
  rw [frameOpenToChart_comp, Scheme.homOfLE_ι]

/-- A comparison on a genuine original overlap is expressed in the two
selected chart frames as a comparison of the original unit restrictions. -/
def frameComparisonOver {y : X} (L : ActualRelativeCanonicalAffineChart p y)
    (V' : (Spec L.ring).Opens) {W : X.Opens}
    (h : W ≤ K.frameOpen V) (h' : W ≤ L.frameOpen V')
    (e : K.line.restrict V.ι ≅ unit V.toScheme) (e' : L.line.restrict V'.ι ≅ unit V'.toScheme)
    (c : K.framedLineOn V h ≅ L.framedLineOn V' h') :
    SheafOfModules.unit (X.ringCatSheaf.over W) ≅
      SheafOfModules.unit (X.ringCatSheaf.over W) :=
  actualSchemeUnitIso_over ((K.framedLineOnIso V h e).symm ≪≫ c ≪≫ L.framedLineOnIso V' h' e')

/-- Reading a comparison in the selected original frames preserves identities. -/
@[simp] theorem frameComparisonOver_refl {W : X.Opens} (h : W ≤ K.frameOpen V)
    (e : K.line.restrict V.ι ≅ unit V.toScheme) :
    K.frameComparisonOver V K V h h e e (Iso.refl _) = Iso.refl _ := by
  rw [frameComparisonOver, show (K.framedLineOnIso V h e).symm ≪≫ Iso.refl _ ≪≫
    K.framedLineOnIso V h e = Iso.refl _ by simp]
  exact actualSchemeUnitIso_over_refl

/-- Reading along a triple of actual chart lines cancels the middle frame
and composes on the same genuine original subopen. -/
theorem frameComparisonOver_trans {y z : X} (L : ActualRelativeCanonicalAffineChart p y)
    (N : ActualRelativeCanonicalAffineChart p z) (V' : (Spec L.ring).Opens)
    (V'' : (Spec N.ring).Opens) {W : X.Opens}
    (h : W ≤ K.frameOpen V) (h' : W ≤ L.frameOpen V') (h'' : W ≤ N.frameOpen V'')
    (e : K.line.restrict V.ι ≅ unit V.toScheme) (e' : L.line.restrict V'.ι ≅ unit V'.toScheme)
    (e'' : N.line.restrict V''.ι ≅ unit V''.toScheme)
    (c : K.framedLineOn V h ≅ L.framedLineOn V' h')
    (d : L.framedLineOn V' h' ≅ N.framedLineOn V'' h'') :
    K.frameComparisonOver V L V' h h' e e' c ≪≫ L.frameComparisonOver V' N V'' h' h'' e' e'' d =
      K.frameComparisonOver V N V'' h h'' e e'' (c ≪≫ d) := by
  simp only [frameComparisonOver, ← actualSchemeUnitIso_over_comp]
  congr 1
  ext1
  simp

/-- The direct and iterated restrictions of the original framed line
identify on the same literal subopen. -/
def framedLineOnRestrictIso {W Z : X.Opens} (h : W ≤ K.frameOpen V) (k : Z ≤ W) :
    K.framedLineOn V (k.trans h) ≅ (K.framedLineOn V h).restrict (X.homOfLE k) :=
  let θ := Scheme.Modules.restrictFunctorCongr (X.homOfLE_homOfLE k h).symm ≪≫
    Scheme.Modules.restrictFunctorComp (X.homOfLE k) (X.homOfLE h)
  θ.app (K.framedLine V)

/-- A selected original chart frame agrees with its successive restriction
to any smaller original open. -/
theorem framedLineOnIso_restrict {W Z : X.Opens} (h : W ≤ K.frameOpen V) (k : Z ≤ W)
    (e : K.line.restrict V.ι ≅ unit V.toScheme) :
    K.framedLineOnIso V (k.trans h) e =
      K.framedLineOnRestrictIso V h k ≪≫
        (Scheme.Modules.restrictFunctor (X.homOfLE k)).mapIso (K.framedLineOnIso V h e) ≪≫
        Scheme.Modules.restrictUnitIso (X.homOfLE k) := by
  let f := X.homOfLE k
  let g := X.homOfLE h
  let a := X.homOfLE (k.trans h)
  let M := K.framedLine V
  let e₀ := K.framedLineIso V e
  let θ := Scheme.Modules.restrictFunctorCongr (X.homOfLE_homOfLE k h).symm ≪≫
    Scheme.Modules.restrictFunctorComp f g
  have hUnit : Scheme.Modules.restrictUnitIso a =
      θ.app (unit (K.frameOpen V).toScheme) ≪≫
        (Scheme.Modules.restrictFunctor f).mapIso (Scheme.Modules.restrictUnitIso g) ≪≫
        Scheme.Modules.restrictUnitIso f := by
    rw [actualRestrictUnitIso_congr (X.homOfLE_homOfLE k h).symm,
      actualRestrictUnitIso_comp f g]
    ext1
    simp [θ]
  rw [framedLineOnIso, hUnit]
  apply Iso.ext
  have hn := θ.hom.naturality e₀.hom
  have hComp := congrArg (fun t => t ≫
    ((Scheme.Modules.restrictFunctor f).mapIso (Scheme.Modules.restrictUnitIso g)).hom ≫
    (Scheme.Modules.restrictUnitIso f).hom) hn
  simpa only [framedLineOnRestrictIso, framedLineOnIso, θ, a, f, g, M, e₀,
    Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp, Category.assoc, NatTrans.comp_app,
    Functor.comp_map, Iso.app_hom] using hComp

/-- Comparing selected frames on an original overlap commutes with passage
along any smaller original open immersion. -/
theorem frameComparisonOver_restrict {y : X} (L : ActualRelativeCanonicalAffineChart p y)
    (V' : (Spec L.ring).Opens) {W Z : X.Opens}
    (h : W ≤ K.frameOpen V) (h' : W ≤ L.frameOpen V') (k : Z ≤ W)
    (e : K.line.restrict V.ι ≅ unit V.toScheme) (e' : L.line.restrict V'.ι ≅ unit V'.toScheme)
    (c : K.framedLineOn V h ≅ L.framedLineOn V' h') :
    K.frameComparisonOver V L V' (k.trans h) (k.trans h') e e'
      (K.framedLineOnRestrictIso V h k ≪≫
        (Scheme.Modules.restrictFunctor (X.homOfLE k)).mapIso c ≪≫
        (L.framedLineOnRestrictIso V' h' k).symm) =
      actualOpenUnitIso_restrict k (K.frameComparisonOver V L V' h h' e e' c) := by
  simp only [frameComparisonOver, ← actualSchemeUnitIso_over_restrict]
  congr 1
  rw [framedLineOnIso_restrict K V h k e, framedLineOnIso_restrict L V' h' k e']
  ext1
  simp [actualSchemeUnitIso_restrict]

/-- An affine frame domain gives a genuine affine open of the original
curve, identified with that exact frame domain. -/
theorem frameOpen_isAffine [IsAffine V.toScheme] : IsAffine (K.frameOpen V).toScheme :=
  IsAffine.of_isIso (K.frameOpenIso V).inv

/-- An actual frame about each original point gives an original open cover. -/
theorem frameOpen_cover (charts : ∀ z : X, ActualRelativeCanonicalAffineChart p z)
    (opens : ∀ z : X, (Spec (charts z).ring).Opens)
    (point : ∀ z : X, ∃ t ∈ opens z, (charts z).toOriginal t = z) :
    iSup (fun z => (charts z).frameOpen (opens z)) = ⊤ := by
  apply top_unique
  intro z _
  obtain ⟨t, ht, htz⟩ := point z
  have hz := frameOpen_mem_of_chart_mem (charts z) (opens z) ht
  have hmem := congrArg (fun w : X => w ∈ (charts z).frameOpen (opens z)) htz
  exact Opens.mem_iSup.mpr ⟨z, hmem.mp hz⟩

end WP.AlgebraicGeometry.MarkedCurves.ActualRelativeCanonicalAffineChart
