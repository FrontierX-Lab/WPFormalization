import Papers.WP.Proof.Geometry.ActualFourMarkedIntrinsicLogarithmicSectionReadout
import Papers.WP.Proof.Geometry.ActualFourMarkedLogarithmicCommonZeroProbe
import Papers.WP.Proof.Geometry.ActualFourMarkedLogarithmicNativeProbeCover

/-! The actual intrinsic logarithmic sections cut out the original finite
common zero scheme on the full residue-coordinate refinement of the original cover. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open WP.Geometry.GlobalFourMarked WP.Geometry.OriginalMarkedCartier WP.Geometry.SectionConormal
open WP.Geometry.IntrinsicConormalMatching.Coherence

namespace WP.Geometry.GlobalConormal

section ProbeCoefficients

variable (K : Type) [Field K] {A : Type} [CommRing A]
variable (i j k : Fin 3) (θ : nativeRing K j →+* A)
  (hk : IsUnit (θ (nativeLogarithmicResidueValues K i j k)))

private abbrev probeSpec := Spec (CommRingCat.of A)

/-- The coefficient of the original intrinsic section in the same actual
logarithmic frame on the chosen affine probe. -/
def actualFourMarkedIntrinsicProbeCoefficient (b : Bool) : A :=
  (Scheme.ΓSpecIso (CommRingCat.of A)).hom
    ((sectionImage (Spec.map (CommRingCat.ofHom θ) ≫ nativeChart K j)
      (actualFourMarkedStableLogarithmicLocalSection K i b) ≫
        (actualFourMarkedStableLogarithmicLocalProbeFrame K i j k θ hk).inv).app ⊤
      (1 : Γ(probeSpec (A := A), ⊤)))

private theorem span_pair_eq_sup {R : Type} [CommRing R] (a b : R) :
    Ideal.span {a, b} = Ideal.span {a} ⊔ Ideal.span {b} := by
  have h : ({a} ∪ {b} : Set R) = {a, b} := by
    ext r
    simp [or_comm]
  rw [← Ideal.span_union, h]

/-- On the same chosen affine probe the actual intrinsic intersection is
computed by base-changing the original equations. -/
theorem actualFourMarkedIntrinsicProbeCoefficient_joint :
    Ideal.span {actualFourMarkedIntrinsicProbeCoefficient K i j k θ hk false,
      actualFourMarkedIntrinsicProbeCoefficient K i j k θ hk true} =
      (Ideal.span {originalLogCutCoefficient K i j false,
        originalLogCutCoefficient K i j true}).map θ := by
  let f := actualFourMarkedIntrinsicProbeCoefficient K i j k θ hk
  let q := fun b => θ (originalLogCutCoefficient K i j b)
  have hf (b : Bool) : Ideal.span {f b} = Ideal.span {q b} :=
    actualFourMarkedStableLogarithmicLocalSection_probe_span K i j k θ hk b
  calc
    _ = Ideal.span {f false} ⊔ Ideal.span {f true} := span_pair_eq_sup _ _
    _ = Ideal.span {q false} ⊔ Ideal.span {q true} := congrArg₂ (· ⊔ ·) (hf false) (hf true)
    _ = Ideal.span {q false, q true} := (span_pair_eq_sup _ _).symm
    _ = _ := by
      symm
      simp only [Ideal.map_span, Set.image_insert_eq, Set.image_singleton, q]

/-- The scheme ideal of the actual intrinsic intersection on the affine
probe is the quotient by the transported original local equations. -/
theorem actualFourMarkedIntrinsicProbe_cutIdeal_top :
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {
      actualFourMarkedIntrinsicProbeCoefficient K i j k θ hk false,
      actualFourMarkedIntrinsicProbeCoefficient K i j k θ hk true})))).ker.ideal
      ⟨⊤, isAffineOpen_top (probeSpec (A := A))⟩ =
        ((Ideal.span {originalLogCutCoefficient K i j false,
          originalLogCutCoefficient K i j true}).map θ).comap
            (Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom := by
  let I : Ideal A := Ideal.span {actualFourMarkedIntrinsicProbeCoefficient K i j k θ hk false,
    actualFourMarkedIntrinsicProbeCoefficient K i j k θ hk true}
  let e := (Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom
  rw [specMap_kernel_top]
  change (RingHom.ker (Ideal.Quotient.mk I)).comap e = _
  rw [Ideal.mk_ker]
  exact congrArg (Ideal.comap e) (actualFourMarkedIntrinsicProbeCoefficient_joint K i j k θ hk)

/-- The actual simultaneous cut of the intrinsic sections on this probe
is the pullback of the original finite common zero scheme. -/
theorem actualFourMarkedIntrinsicProbe_cutIdeal_comap :
    (originalFourMarkedLogarithmicCommonZeroIdeal K).comap
      (Spec.map (CommRingCat.ofHom θ) ≫ originalLogCutChart K i j) =
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {
        actualFourMarkedIntrinsicProbeCoefficient K i j k θ hk false,
        actualFourMarkedIntrinsicProbeCoefficient K i j k θ hk true})))).ker := by
  rw [originalFourMarkedLogarithmicCommonZeroIdeal_comap_probe,
    ← actualFourMarkedIntrinsicProbeCoefficient_joint]

end ProbeCoefficients

variable (K : Type) [Field K]

private def probeCut (a : OriginalLogarithmicProbeIndex) :
    (originalLogarithmicProbeScheme K a).IdealSheafData :=
  let c := actualFourMarkedIntrinsicProbeCoefficient K a.1.1 a.1.2 a.2
    (originalLogarithmicProbeRingMap K a) (originalLogarithmicProbeResidue_unit K a)
  (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {c false, c true})))).ker

private theorem probeCut_eq (a : OriginalLogarithmicProbeIndex) :
    probeCut K a = (originalFourMarkedLogarithmicCommonZeroIdeal K).comap
      (originalLogarithmicProbeChart K a) :=
  (actualFourMarkedIntrinsicProbe_cutIdeal_comap K a.1.1 a.1.2 a.2
    (originalLogarithmicProbeRingMap K a) (originalLogarithmicProbeResidue_unit K a)).symm

/-- The original intrinsic cut is assembled from the literal two section
quotients on the whole residue-coordinate refinement. -/
def actualFourMarkedIntrinsicCommonZeroIdeal : (Total K).IdealSheafData :=
  ⨅ a, (probeCut K a).map (originalLogarithmicProbeChart K a)

/-- The two actual logarithmic sections give precisely the original finite
common zero scheme, including its ideal sheaf. -/
theorem actualFourMarkedIntrinsicCommonZeroIdeal_eq :
    actualFourMarkedIntrinsicCommonZeroIdeal K =
      originalFourMarkedLogarithmicCommonZeroIdeal K := by
  let I := actualFourMarkedIntrinsicCommonZeroIdeal K
  let J := originalFourMarkedLogarithmicCommonZeroIdeal K
  apply le_antisymm
  · apply Scheme.IdealSheafData.le_of_iSup_eq_top (originalLogarithmicProbeAffine K)
      (originalLogarithmicProbeAffine_cover K)
    intro a
    let f := originalLogarithmicProbeChart K a
    let U := originalLogarithmicProbeAffine K a
    let V : (originalLogarithmicProbeScheme K a).affineOpens := ⟨⊤, isAffineOpen_top _⟩
    let e := (f.appIso V).inv.hom
    have he : Function.Surjective e := (ConcreteCategory.bijective_of_isIso (f.appIso V).inv).2
    have hL : I.comap f ≤ probeCut K a := Scheme.IdealSheafData.le_map_iff_comap_le.mp
      (iInf_le (fun b : OriginalLogarithmicProbeIndex =>
        (probeCut K b).map (originalLogarithmicProbeChart K b)) a)
    rw [probeCut_eq K a] at hL
    have hV : (I.comap f).ideal V ≤ (J.comap f).ideal V := hL V
    rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion I f V,
      Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion J f V] at hV
    exact (Ideal.comap_le_comap_iff_of_surjective e he (I.ideal U) (J.ideal U)).mp hV
  · apply le_iInf
    intro a
    rw [probeCut_eq K a]
    exact Scheme.IdealSheafData.le_map_comap J (originalLogarithmicProbeChart K a)

end WP.Geometry.GlobalConormal
