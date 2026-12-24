import Mathlib.AlgebraicGeometry.AffineTransitionLimit
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Away.Basic

/-! The original local spectrum as the limit of all its original principal neighborhoods. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] (p : Ideal R) [p.IsPrime]

/-- Denominators of the actual principal opens through the original prime. -/
structure ActualPrincipalNeighbourhoodIndex where
  denominator : R
  notMem : denominator ∉ p

private abbrev Index := ActualPrincipalNeighbourhoodIndex p

instance : Preorder (Index p) where
  le a b := a.denominator ∣ b.denominator
  le_refl _ := dvd_refl _
  le_trans _ _ _ := dvd_trans

private def one : Index p := ⟨1, Ideal.one_notMem p⟩

instance : Nonempty (Index p) := ⟨one p⟩

instance : IsDirectedOrder (Index p) where
  directed a b := ⟨⟨a.denominator * b.denominator,
    fun h => ((inferInstance : p.IsPrime).mem_or_mem h).elim a.notMem b.notMem⟩,
    dvd_mul_right _ _, dvd_mul_left _ _⟩

private abbrev A (a : Index p) := Localization.Away a.denominator

private def transition {a b : Index p} (f : a ⟶ b) : A p a →+* A p b :=
  IsLocalization.Away.lift (g := algebraMap R (A p b)) a.denominator
    (IsLocalization.Away.isUnit_of_dvd (S := A p b) b.denominator (leOfHom f))

omit [p.IsPrime] in
@[simp]
private theorem transition_algebraMap {a b : Index p} (f : a ⟶ b) (r : R) :
    transition p f (algebraMap R (A p a) r) = algebraMap R (A p b) r :=
  IsLocalization.Away.lift_eq _ _ _

private def ringDiagram : Index p ⥤ CommRingCat.{0} where
  obj a := CommRingCat.of (A p a)
  map f := CommRingCat.ofHom (transition p f)
  map_id a := by
    apply CommRingCat.hom_ext
    apply IsLocalization.ringHom_ext (Submonoid.powers a.denominator)
    apply RingHom.ext
    intro r
    exact transition_algebraMap p (𝟙 a) r
  map_comp {a b c} f g := by
    apply CommRingCat.hom_ext
    apply IsLocalization.ringHom_ext (Submonoid.powers a.denominator)
    apply RingHom.ext
    intro r
    change transition p (f ≫ g) (algebraMap R (A p a) r) =
      transition p g (transition p f (algebraMap R (A p a) r))
    rw [transition_algebraMap, transition_algebraMap, transition_algebraMap]

private def toPrime (a : Index p) : A p a →+* Localization.AtPrime p :=
  IsLocalization.Away.lift (g := algebraMap R (Localization.AtPrime p)) a.denominator
    (IsLocalization.map_units (Localization.AtPrime p)
    (⟨a.denominator, a.notMem⟩ : p.primeCompl))

@[simp]
private theorem toPrime_algebraMap (a : Index p) (r : R) :
    toPrime p a (algebraMap R (A p a) r) = algebraMap R (Localization.AtPrime p) r :=
  IsLocalization.Away.lift_eq _ _ _

private def primeRingCocone : Cocone (ringDiagram p) where
  pt := CommRingCat.of (Localization.AtPrime p)
  ι := {
    app := fun a => CommRingCat.ofHom (toPrime p a)
    naturality := by
      intro a b f
      change CommRingCat.ofHom (transition p f) ≫ CommRingCat.ofHom (toPrime p b) =
        CommRingCat.ofHom (toPrime p a) ≫ 𝟙 (CommRingCat.of (Localization.AtPrime p))
      rw [Category.comp_id]
      apply CommRingCat.hom_ext
      apply IsLocalization.ringHom_ext (Submonoid.powers a.denominator)
      apply RingHom.ext
      intro r
      change toPrime p b (transition p f (algebraMap R (A p a) r)) =
        toPrime p a (algebraMap R (A p a) r)
      rw [transition_algebraMap, toPrime_algebraMap, toPrime_algebraMap] }

private def fromOne (s : Cocone (ringDiagram p)) : R →+* s.pt :=
  (s.ι.app (one p)).hom.comp (algebraMap R (A p (one p)))

private theorem fromOne_eq (s : Cocone (ringDiagram p)) (a : Index p) (r : R) :
    fromOne p s r = s.ι.app a (algebraMap R (A p a) r) := by
  let f : one p ⟶ a := homOfLE (one_dvd a.denominator)
  have h := ConcreteCategory.congr_hom (s.ι.naturality f) (algebraMap R (A p (one p)) r)
  change s.ι.app a (transition p f (algebraMap R (A p (one p)) r)) = fromOne p s r at h
  rw [transition_algebraMap] at h
  exact h.symm

private def fromPrime (s : Cocone (ringDiagram p)) : Localization.AtPrime p →+* s.pt :=
  IsLocalization.lift (g := fromOne p s) (fun a : p.primeCompl => by
    let i : Index p := ⟨a.val, a.property⟩
    rw [fromOne_eq p s i]
    exact (IsLocalization.Away.algebraMap_isUnit (S := A p i) i.denominator).map (s.ι.app i).hom)

private theorem fromPrime_algebraMap (s : Cocone (ringDiagram p)) (r : R) :
    fromPrime p s (algebraMap R (Localization.AtPrime p) r) = fromOne p s r :=
  IsLocalization.lift_eq _ _

private def primeRingCocone_isColimit : IsColimit (primeRingCocone p) where
  desc s := CommRingCat.ofHom (fromPrime p s)
  fac s a := by
    let f : A p a →+* s.pt := (s.ι.app a).hom
    apply CommRingCat.hom_ext
    change (fromPrime p s).comp (toPrime p a) = f
    apply IsLocalization.ringHom_ext (Submonoid.powers a.denominator)
    apply RingHom.ext
    intro r
    change fromPrime p s (toPrime p a (algebraMap R (A p a) r)) =
      s.ι.app a (algebraMap R (A p a) r)
    rw [toPrime_algebraMap, fromPrime_algebraMap, fromOne_eq]
  uniq s m hm := by
    let f : Localization.AtPrime p →+* s.pt := m.hom
    apply CommRingCat.hom_ext
    change f = fromPrime p s
    apply IsLocalization.ringHom_ext p.primeCompl
    apply RingHom.ext
    intro r
    have h := ConcreteCategory.congr_hom (hm (one p)) (algebraMap R (A p (one p)) r)
    change m (toPrime p (one p) (algebraMap R (A p (one p)) r)) = fromOne p s r at h
    rw [toPrime_algebraMap] at h
    exact h.trans (fromPrime_algebraMap p s r).symm

/-- The original affine principal neighborhoods, with actual localization maps. -/
def actualPrincipalNeighbourhoodDiagram : (Index p)ᵒᵖ ⥤ Scheme.{0} :=
  (ringDiagram p).op ⋙ Scheme.Spec

/-- The cone maps are the actual maps from the prime localization to the principal neighborhoods. -/
def actualPrincipalNeighbourhoodCone : Cone (actualPrincipalNeighbourhoodDiagram p) :=
  Scheme.Spec.mapCone (primeRingCocone p).op

/-- The original prime-localized spectrum is the inverse limit of the principal opens through it. -/
def actualPrincipalNeighbourhoodCone_isLimit : IsLimit (actualPrincipalNeighbourhoodCone p) := by
  let : Scheme.Spec.IsRightAdjoint := ΓSpec.adjunction.isRightAdjoint
  exact isLimitOfPreserves Scheme.Spec (primeRingCocone_isColimit p).op

/-- Each original neighborhood lies in the original affine base via its principal open embedding. -/
def actualPrincipalNeighbourhoodToBase : actualPrincipalNeighbourhoodDiagram p ⟶
    (Functor.const (Index p)ᵒᵖ).obj (Spec (CommRingCat.of R)) where
  app a := Spec.map (CommRingCat.ofHom (algebraMap R (A p a.unop)))
  naturality := by
    intro a b f
    change Spec.map (CommRingCat.ofHom (transition p f.unop)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (A p b.unop))) =
        Spec.map (CommRingCat.ofHom (algebraMap R (A p a.unop))) ≫
          𝟙 (Spec (CommRingCat.of R))
    rw [Category.comp_id, ← Spec.map_comp]
    apply congrArg Spec.map
    exact CommRingCat.hom_ext (RingHom.ext (transition_algebraMap p f.unop))

theorem actualPrincipalNeighbourhoodCone_toBase (a : (Index p)ᵒᵖ) :
    (actualPrincipalNeighbourhoodCone p).π.app a ≫ (actualPrincipalNeighbourhoodToBase p).app a =
      Spec.map (CommRingCat.ofHom (algebraMap R (Localization.AtPrime p))) := by
  change Spec.map (CommRingCat.ofHom (toPrime p a.unop)) ≫
    Spec.map (CommRingCat.ofHom (algebraMap R (A p a.unop))) = _
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  exact CommRingCat.hom_ext (RingHom.ext (toPrime_algebraMap p a.unop))

instance (a : (Index p)ᵒᵖ) : IsOpenImmersion ((actualPrincipalNeighbourhoodToBase p).app a) :=
  IsOpenImmersion.of_isLocalization a.unop.denominator

instance (a : (Index p)ᵒᵖ) : IsAffine ((actualPrincipalNeighbourhoodDiagram p).obj a) :=
  inferInstanceAs (IsAffine (Spec (CommRingCat.of (A p a.unop))))

instance {a b : (Index p)ᵒᵖ} (f : a ⟶ b) :
    IsAffineHom ((actualPrincipalNeighbourhoodDiagram p).map f) := inferInstance

instance {a b : (Index p)ᵒᵖ} (f : a ⟶ b) :
    Mono ((actualPrincipalNeighbourhoodDiagram p).map f) := by
  let t := actualPrincipalNeighbourhoodToBase p
  have h : (actualPrincipalNeighbourhoodDiagram p).map f ≫ t.app b = t.app a := by
    calc
      _ = t.app a ≫ 𝟙 (Spec (CommRingCat.of R)) := t.naturality f
      _ = _ := Category.comp_id _
  exact mono_of_mono_fac h

/-- The coefficient ring of an original principal neighborhood. -/
abbrev actualPrincipalNeighbourhoodRing (i : Index p) := A p i

/-- The transition on the actual principal localization rings. -/
abbrev actualPrincipalNeighbourhoodRingMap {i j : Index p} (f : i ⟶ j) := transition p f

/-- The actual map from a neighborhood coefficient ring to the original local ring. -/
def actualPrincipalNeighbourhoodRingToLocal (i : Index p) :
    actualPrincipalNeighbourhoodRing p i →+* Localization.AtPrime p := toPrime p i

private def fractionAt (i : Index p) (a b : R) (hb : b ∣ i.denominator) : A p i :=
  algebraMap R (A p i) a *
    (↑(IsLocalization.Away.isUnit_of_dvd (S := A p i) i.denominator hb).unit⁻¹ : A p i)

omit [p.IsPrime] in
private theorem fractionAt_spec (i : Index p) (a b : R) (hb : b ∣ i.denominator) :
    fractionAt p i a b hb * algebraMap R (A p i) b = algebraMap R (A p i) a := by
  let v := (IsLocalization.Away.isUnit_of_dvd (S := A p i) i.denominator hb).unit
  have hv : (v : A p i) = algebraMap R (A p i) b := IsUnit.unit_spec _
  change (algebraMap R (A p i) a * (↑v⁻¹ : A p i)) * algebraMap R (A p i) b = _
  rw [mul_assoc, ← hv, v.inv_mul, mul_one]

private theorem toPrime_fractionAt (i : Index p) (a : R) (b : p.primeCompl)
    (hb : (b : R) ∣ i.denominator) (z : Localization.AtPrime p)
    (hz : z * algebraMap R (Localization.AtPrime p) b = algebraMap R (Localization.AtPrime p) a) :
    toPrime p i (fractionAt p i a b hb) = z := by
  apply (IsLocalization.map_units (Localization.AtPrime p) b).mul_left_inj.mp
  rw [hz, ← toPrime_algebraMap p i (b : R), ← map_mul, fractionAt_spec, toPrime_algebraMap]

private theorem exists_lifts_firstUnit (a b : Localization.AtPrime p) (ha : IsUnit a) :
    ∃ (i : Index p) (a' b' : A p i), toPrime p i a' = a ∧ toPrime p i b' = b ∧ IsUnit a' := by
  obtain ⟨⟨x, s⟩, hx⟩ := IsLocalization.surj p.primeCompl a
  obtain ⟨⟨y, t⟩, hy⟩ := IsLocalization.surj p.primeCompl b
  have hx' : x ∈ p.primeCompl := by
    apply (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime p) p x).mp
    rw [← hx]
    exact ha.mul (IsLocalization.map_units (Localization.AtPrime p) s)
  let i : Index p := ⟨(s.val * t.val) * x,
    p.primeCompl.mul_mem (p.primeCompl.mul_mem s.property t.property) hx'⟩
  have hs : (s : R) ∣ i.denominator := dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _)
  have ht : (t : R) ∣ i.denominator := dvd_trans (dvd_mul_left _ _) (dvd_mul_right _ _)
  have hxn : x ∣ i.denominator := dvd_mul_left _ _
  refine ⟨i, fractionAt p i x s hs, fractionAt p i y t ht,
    toPrime_fractionAt p i x s hs a hx, toPrime_fractionAt p i y t ht b hy, ?_⟩
  exact (IsLocalization.Away.isUnit_of_dvd (S := A p i) i.denominator hxn).mul
    ((IsLocalization.Away.isUnit_of_dvd (S := A p i) i.denominator hs).unit⁻¹).isUnit

/-- The two actual local cubic coefficients lift to one original principal neighborhood,
with one coefficient still a unit on the entire neighborhood. -/
theorem exists_actualPrincipalNeighbourhood_puncturedCoefficientLift
    (a b : Localization.AtPrime p) (h : IsUnit a ∨ IsUnit b) :
    ∃ (i : Index p) (a' b' : actualPrincipalNeighbourhoodRing p i),
      actualPrincipalNeighbourhoodRingToLocal p i a' = a ∧
      actualPrincipalNeighbourhoodRingToLocal p i b' = b ∧ (IsUnit a' ∨ IsUnit b') := by
  rcases h with ha | hb
  · obtain ⟨i, a', b', ha', hb', hUnit⟩ := exists_lifts_firstUnit p a b ha
    exact ⟨i, a', b', ha', hb', Or.inl hUnit⟩
  · obtain ⟨i, b', a', hb', ha', hUnit⟩ := exists_lifts_firstUnit p b a hb
    exact ⟨i, a', b', ha', hb', Or.inr hUnit⟩

end WP.AlgebraicGeometry.MarkedCurves
