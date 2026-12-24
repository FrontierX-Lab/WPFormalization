import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeAtlas

/-! The common Cartesian family and both flat maps on the marked isomorphism scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge

local notation "ground" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} {A B L : CommRingCat.{0}}

/-- A universal comparison of two local families with both étale structure maps. -/
structure EtaleComparison (q : Spec A ⟶ ground) (p : Spec B ⟶ ground)
    (G : StableMarkedCurveFamily (Spec A) g n) (F : StableMarkedCurveFamily (Spec B) g n) where
  W : Scheme.{0}
  span : MarkedChartSpan q p G F W
  universal : span.Universal
  left : Etale span.left
  right : Etale span.right

/-- An affine piece of the comparison still carries the original marked isomorphism. -/
structure AffineComparison (q : Spec A ⟶ ground) (p : Spec B ⟶ ground)
    (G : StableMarkedCurveFamily (Spec A) g n) (F : StableMarkedCurveFamily (Spec B) g n)
    (L : CommRingCat.{0}) where
  span : MarkedChartSpan q p G F (Spec L)
  left : Etale span.left
  right : Etale span.right

section Local

variable {q : Spec A ⟶ ground} {p : Spec B ⟶ ground}
    {G : StableMarkedCurveFamily (Spec A) g n} {F : StableMarkedCurveFamily (Spec B) g n}

/-- The entire comparison of affine charts is affine by finiteness of the stable diagonal. -/
theorem EtaleComparison.isAffine (D : EtaleComparison q p G F) (hr : 2 < 2 * g + n) :
    IsAffine D.W := by
  obtain ⟨Q, ⟨e⟩, _, hfin, _, _⟩ := exists_actualStableFiniteDiagonal
    (cartesianStableFamily G (pullback.fst q p))
    (cartesianStableFamily F (pullback.snd q p))
    (pullback.fst q p ≫ q) hr
  let C : MarkedChartSpan q p G F Q.left := MarkedChartSpan.represented e
  obtain ⟨f,_,_⟩ := D.span.exists_iso C D.universal (MarkedChartSpan.represented_universal e)
  let _ : IsAffine Q.left := isAffine_of_isAffineHom Q.hom
  exact isAffine_of_isAffineHom f.hom

def EtaleComparison.affine (D : EtaleComparison q p G F) (a : Spec L ⟶ D.W)
    [IsOpenImmersion a] : AffineComparison q p G F L where
  span := D.span.reindex a
  left := by
    let _ := D.left
    change Etale (a ≫ D.span.left)
    infer_instance
  right := by
    let _ := D.right
    change Etale (a ≫ D.span.right)
    infer_instance

namespace AffineComparison

variable (E : AffineComparison q p G F L)

abbrev projection := E.span.projection
abbrev toLeft := E.span.toLeft
abbrev toRight := E.span.toRight

abbrev leftAlg : Algebra A L := (Spec.preimage E.span.left).hom.toAlgebra
abbrev rightAlg : Algebra B L := (Spec.preimage E.span.right).hom.toAlgebra

theorem leftFlat : let _ := E.leftAlg; Module.Flat A L := by
  change (Spec.preimage E.span.left).hom.Flat
  rw [← Flat.SpecMap_iff, Spec.map_preimage]
  let _ := E.left
  infer_instance

theorem rightFlat : let _ := E.rightAlg; Module.Flat B L := by
  change (Spec.preimage E.span.right).hom.Flat
  rw [← Flat.SpecMap_iff, Spec.map_preimage]
  let _ := E.right
  infer_instance

theorem leftCart : let _ := E.leftAlg;
    IsPullback E.toLeft E.projection G.prestable.projection (Spec.algebraMap A L) := by
  change IsPullback _ _ _ (Spec.map (Spec.preimage E.span.left))
  rw [Spec.map_preimage]
  exact E.span.leftCart

theorem rightCart : let _ := E.rightAlg;
    IsPullback E.toRight E.projection F.prestable.projection (Spec.algebraMap B L) := by
  change IsPullback _ _ _ (Spec.map (Spec.preimage E.span.right))
  rw [Spec.map_preimage]
  exact E.span.rightCart

end AffineComparison

end Local

section Restriction

variable {T S W : Scheme.{0}} {q : T ⟶ ground} {p : S ⟶ ground}
    {G : StableMarkedCurveFamily T g n} {F : StableMarkedCurveFamily S g n}

/-- Restrict a represented comparison on both sides along the chosen frame charts. -/
def restrictSpan (C : MarkedChartSpan q p G F W) (hc : C.Universal)
    (hl : Etale C.left) (hr : Etale C.right)
    (u : Spec A ⟶ T) (v : Spec B ⟶ S) [IsOpenImmersion u] [IsOpenImmersion v] :
    EtaleComparison (u ≫ q) (v ≫ p) (cartesianStableFamily G u) (cartesianStableFamily F v) := by
  let D := C.flip.restrictRight u
  have hd : D.Universal := C.flip.restrictRight_universal u (C.universal_flip hc)
  refine ⟨_, D.flip.restrictRight v, D.flip.restrictRight_universal v (D.universal_flip hd), ?_, ?_⟩
  · change Etale (pullback.fst (pullback.fst C.left u ≫ C.right) v ≫ pullback.snd C.left u)
    infer_instance
  · change Etale (pullback.snd (pullback.fst C.left u ≫ C.right) v)
    infer_instance

end Restriction

open StableReal

variable (hr : 2 < 2 * g + n) (i j : Charts hr)

private theorem original_span :
    ∃ (W : Scheme.{0}) (C : MarkedChartSpan (families hr i).ground (families hr j).ground
      (families hr i).family (families hr j).family W),
      C.Universal ∧ Etale C.left ∧ Etale C.right := by
  obtain ⟨W,C,hu,ht,_⟩ := atlas hr (families hr i)
  obtain ⟨V,D,hd,he,_⟩ := atlas hr (families hr j)
  obtain ⟨e,h,_⟩ := (C j).flip.exists_iso (D i) ((C j).universal_flip (hu j)) (hd i)
  refine ⟨_,C j,hu j,ht j,?_⟩
  let _ := he i
  change Etale (C j).flip.left
  rw [← h]
  infer_instance

/-- The comparison scheme for the restricted families of the original stable atlas. -/
def overlap (u : Spec A ⟶ (families hr i).base) (v : Spec B ⟶ (families hr j).base)
    [IsOpenImmersion u] [IsOpenImmersion v] :
    EtaleComparison (u ≫ (families hr i).ground) (v ≫ (families hr j).ground)
      (cartesianStableFamily (families hr i).family u)
      (cartesianStableFamily (families hr j).family v) := by
  let C := (original_span hr i j).choose_spec.choose
  have h := (original_span hr i j).choose_spec.choose_spec
  exact restrictSpan C h.1 h.2.1 h.2.2 u v

end WP.AlgebraicGeometry.MarkedCurves.Hodge
