import Papers.WP.Proof.Geometry.ActualFourMarkedGlobalLogarithmicCanonicalComparison
import Papers.WP.Proof.Geometry.ActualFourMarkedLogarithmicGlobalSectionReadout

/-! The same two original global sections have their actual original
Cartier equations after passage to the stable logarithmic canonical line. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory
open WP.Geometry.OriginalMarkedCartier WP.Geometry.GlobalFourMarked WP.Geometry.SectionConormal
open WP.Geometry.IntrinsicConormalMatching.Coherence

namespace WP.Geometry.GlobalConormal

variable (K : Type) [Field K]

/-- The two original global sections read on the actual stable
logarithmic canonical line on each original affine base chart. -/
def actualFourMarkedStableLogarithmicLocalSection (i : Fin 3) (b : Bool) :
    unit (ProjectiveMarkedSmoothing.Family K) ⟶
      actualFourMarkedOriginalStableCanonicalLogLine K i :=
  sectionImage (localInclusion K i) (actualFourMarkedGlobalLogarithmicSection K b) ≫
    (actualFourMarkedGlobalLogarithmicLine_stableLocalIso K i).hom

variable {A : Type} [CommRing A] (i j k : Fin 3) (θ : nativeRing K j →+* A)
  (hk : IsUnit (θ (nativeLogarithmicResidueValues K i j k)))

private abbrev X := Spec (CommRingCat.of A)
private abbrev g := Spec.map (CommRingCat.ofHom θ) ≫ nativeChart K j
private abbrev p := Spec.map (CommRingCat.ofHom θ) ≫ originalLogCutChart K i j
private abbrev f := localInclusion K i
private abbrev q := actualFourMarkedGlobalLogarithmicLine K
private theorem originalProbe_comp : p K i j θ = g K j θ ≫ f K i :=
  (Category.assoc _ _ _).symm

/-- The actual normalized unit probe frame is transported to the
same stable canonical line by the now identified original logarithmic line. -/
def actualFourMarkedStableLogarithmicLocalProbeFrame :
    unit (X (A := A)) ≅ (Scheme.Modules.pullback (g K j θ)).obj
      (actualFourMarkedOriginalStableCanonicalLogLine K i) :=
  actualFourMarkedLogarithmicNativeProbeFrame K i j k θ hk ≪≫
    (Scheme.Modules.pullbackCongr (originalProbe_comp K i j θ)).app (q K) ≪≫
    ((Scheme.Modules.pullbackComp (g K j θ) (f K i)).app (q K)).symm ≪≫
    (Scheme.Modules.pullback (g K j θ)).mapIso
      (actualFourMarkedGlobalLogarithmicLine_stableLocalIso K i)

/-- In this actual canonical line frame the two original sections
give the same two original Cartier coefficients up to the same denominator. -/
theorem actualFourMarkedStableLogarithmicLocalSection_probe (b : Bool) :
    let r := (hk.unit⁻¹).val * θ (originalLogCutCoefficient K i j b)
    sectionImage (g K j θ) (actualFourMarkedStableLogarithmicLocalSection K i b) =
      Scalars.multiply (X (A := A)) ((Scheme.ΓSpecIso (CommRingCat.of A)).inv r) ≫
        (actualFourMarkedStableLogarithmicLocalProbeFrame K i j k θ hk).hom := by
  intro r
  let s := actualFourMarkedGlobalLogarithmicSection K b
  let d := (actualFourMarkedGlobalLogarithmicLine_stableLocalIso K i).hom
  change sectionImage (g K j θ) (sectionImage (f K i) s ≫ d) = _
  rw [← sectionImage_post, ← sectionImage_comp_inv,
    ← sectionImage_congr (originalProbe_comp K i j θ),
    actualFourMarkedGlobalLogarithmicSection_nativeProbe K i j k θ hk b]
  simp only [actualFourMarkedStableLogarithmicLocalProbeFrame, Iso.trans_hom, Iso.symm_hom,
    Iso.app_hom, Iso.app_inv, Functor.mapIso_hom, Category.assoc]
  rfl

/-- The original probe coefficient of the actual stable logarithmic
section is the original Cartier equation in the actual unit normalization. -/
theorem actualFourMarkedStableLogarithmicLocalSection_probe_coefficient (b : Bool) :
    let E := actualFourMarkedStableLogarithmicLocalProbeFrame K i j k θ hk
    let c := (sectionImage (g K j θ) (actualFourMarkedStableLogarithmicLocalSection K i b) ≫
      E.inv).app ⊤ (1 : Γ(X (A := A), ⊤))
    (Scheme.ΓSpecIso (CommRingCat.of A)).hom c =
      (hk.unit⁻¹).val * θ (originalLogCutCoefficient K i j b) := by
  intro E x
  let e := Scheme.ΓSpecIso (CommRingCat.of A)
  let c := θ (originalLogCutCoefficient K i j b)
  let r := (hk.unit⁻¹).val * c
  change e.hom ((sectionImage _ _ ≫ E.inv).app ⊤ (1 : Γ(X (A := A), ⊤))) = _
  rw [actualFourMarkedStableLogarithmicLocalSection_probe K i j k θ hk b, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]
  have hScalar : (Scalars.multiply (X (A := A)) (e.inv r)).app ⊤
      (1 : Γ(X (A := A), ⊤)) = e.inv r := by
    rw [Scalars.multiply_value, one_mul]
    change (X (A := A)).presheaf.map (𝟙 (Opposite.op ⊤)) (e.inv r) = e.inv r
    rw [(X (A := A)).presheaf.map_id, CommRingCat.id_apply]
  rw [hScalar]
  exact e.inv_hom_id_apply r

/-- The principal ideals of the actual stable logarithmic sections
are the original principal ideals used in the actual regular Cartier cut. -/
theorem actualFourMarkedStableLogarithmicLocalSection_probe_span (b : Bool) :
    let E := actualFourMarkedStableLogarithmicLocalProbeFrame K i j k θ hk
    let c := (sectionImage (g K j θ) (actualFourMarkedStableLogarithmicLocalSection K i b) ≫
      E.inv).app ⊤ (1 : Γ(X (A := A), ⊤))
    Ideal.span {(Scheme.ΓSpecIso (CommRingCat.of A)).hom c} =
      Ideal.span {θ (originalLogCutCoefficient K i j b)} := by
  intro E c
  let e := Scheme.ΓSpecIso (CommRingCat.of A)
  let a := θ (originalLogCutCoefficient K i j b)
  let r := (hk.unit⁻¹).val * a
  have h : e.hom c = r :=
    actualFourMarkedStableLogarithmicLocalSection_probe_coefficient K i j k θ hk b
  calc
    Ideal.span {e.hom c} = Ideal.span {r} := congrArg (fun x : A => Ideal.span {x}) h
    _ = Ideal.span {a} := Ideal.span_singleton_mul_left_unit (hk.unit⁻¹).isUnit a

end WP.Geometry.GlobalConormal
