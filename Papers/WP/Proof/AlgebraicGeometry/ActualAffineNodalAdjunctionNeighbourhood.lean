import Papers.WP.Proof.AlgebraicGeometry.ActualAffineRelativeNodeChartReadout
import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeNodeChartCover
import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleOpenFaithfullyFlatChart

/-! The actual relative node neighbourhood restricts to a faithfully flat
affine étale chart of an original Zariski neighbourhood of the curve point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct
open WP.AlgebraicGeometry.UniversalSmoothing WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] {X Y : Scheme.{0}}
  (p : X ⟶ Spec (CommRingCat.of R)) (j : Y ⟶ X)

/-- A faithfully flat affine refinement of an actual node chart in its original curve. -/
structure ActualAffineNodalAdjunctionNeighbourhood (x : X) (c : ActualRelativeStandardNodeChart p j) where
  A : Type
  B : Type
  [ringA : CommRing A]
  [ringB : CommRing B]
  [groundA : Algebra R A]
  [groundB : Algebra R B]
  [coverAlgebra : Algebra A B]
  [groundTower : IsScalarTower R A B]
  [coverEtale : Algebra.Etale A B]
  [coverFaithfullyFlat : Module.FaithfullyFlat A B]
  base : Spec (CommRingCat.of A) ⟶ X
  [baseOpen : IsOpenImmersion base]
  point : Spec (CommRingCat.of A)
  point_eq : base point = x
  ground_eq : base ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R A))
  refine : Spec (CommRingCat.of B) ⟶ Y
  [refineEtale : Etale refine]
  cover_eq : refine ≫ j = Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ base

variable {p j}

/-- Every point on the original relative node chart determines an actual
principal neighbourhood and its faithfully flat affine refinement. -/
theorem exists_actualAffineNodalAdjunctionNeighbourhood [Etale j]
    (c : ActualRelativeStandardNodeChart p j) (y : Y) :
    Nonempty (ActualAffineNodalAdjunctionNeighbourhood p j (j y) c) := by
  obtain ⟨A, a, ha, x, hx⟩ := Scheme.exists_Spec_apply_eq (j y)
  let : IsOpenImmersion a := ha
  obtain ⟨w, hwy, hwx⟩ := Scheme.Pullback.exists_preimage_pullback (f := j) (g := a) y x hx.symm
  obtain ⟨B, b, hb, z, hz⟩ := Scheme.exists_Spec_apply_eq w
  let : IsOpenImmersion b := hb
  let k := b ≫ pullback.fst j a
  let l := b ≫ pullback.snd j a
  have hl : l ≫ a = k ≫ j := by
    change (b ≫ pullback.snd j a) ≫ a = (b ≫ pullback.fst j a) ≫ j
    rw [Category.assoc, Category.assoc, pullback.condition]
  let r := Spec.preimage (a ≫ p)
  let f := Spec.preimage l
  let : Algebra R A := r.hom.toAlgebra
  let : Algebra A B := f.hom.toAlgebra
  have hr : Spec.map r = a ≫ p := Spec.map_preimage _
  have hf : Spec.map f = l := Spec.map_preimage _
  have hEtale : Etale (Spec.map f) := hf.symm ▸ inferInstanceAs (Etale l)
  let : Algebra.Etale A B := (HasRingHomProperty.Spec_iff (P := @Etale)).mp hEtale
  obtain ⟨d, hd, hff, hE, hβ⟩ := actualEtaleAffineChart_faithfullyFlatAt (A := A) (B := B) z
  let U := Localization.Away d
  let T := U ⊗[A] B
  let : Algebra R U := inferInstance
  let : Algebra R T := inferInstanceAs (Algebra R (U ⊗[A] B))
  let : IsScalarTower R U T := inferInstanceAs (IsScalarTower R U (U ⊗[A] B))
  let : Module.FaithfullyFlat U T := hff
  let : Algebra.Etale U T := hE
  let α := Spec.map (CommRingCat.ofHom (algebraMap A U))
  let β := Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := A) (A := U) (B := B)).toRingHom)
  let δ := Spec.map (CommRingCat.ofHom (algebraMap U T))
  let : IsOpenImmersion α := IsOpenImmersion.of_isLocalization d
  let : Etale β := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr hβ
  have hPoint : x ∈ Set.range α := by
    change x ∈ Set.range (PrimeSpectrum.comap (algebraMap A U))
    rw [PrimeSpectrum.localization_away_comap_range U d]
    have hx' : Spec.map f z = x := by
      rw [hf]
      change (b ≫ pullback.snd j a) z = x
      rw [Scheme.Hom.comp_apply, hz, hwx]
    rw [← hx']
    exact hd
  obtain ⟨q, hq⟩ := hPoint
  have hSquare : δ ≫ α = β ≫ l := by
    let e := actualAffineMarkedTensorPullbackIso (R := A) (A := B) (B := U)
    have hf' : (Spec.map (CommRingCat.ofHom (algebraMap A B))) = l := hf
    rw [← hf']
    apply (cancel_epi e.hom).mp
    rw [← Category.assoc, ← Category.assoc, actualAffineMarkedTensorPullbackIso_fst,
      actualAffineMarkedTensorPullbackIso_snd]
    exact pullback.condition.symm
  refine ⟨{
    A := U
    B := T
    base := α ≫ a
    point := q
    point_eq := ?_
    ground_eq := ?_
    refine := β ≫ k
    cover_eq := ?_ }⟩
  · rw [Scheme.Hom.comp_apply, hq]
    exact hx
  · rw [Category.assoc, ← hr, ← Spec.map_comp]
    rfl
  · change (β ≫ k) ≫ j = δ ≫ α ≫ a
    rw [Category.assoc, ← hl, ← Category.assoc δ, ← Category.assoc β, hSquare]

/-- The actual faithfully flat refinement carries the ring maps of the
same relative node chart. -/
def ActualAffineNodalAdjunctionNeighbourhood.chartMaps
    {x : X} {c : ActualRelativeStandardNodeChart p j}
    (N : ActualAffineNodalAdjunctionNeighbourhood p j x c) :
    letI := N.ringB
    letI := N.groundB
    letI := c.coeffRing
    ActualAffineRelativeNodeChartMaps R c.coeff N.B := by
  letI := N.ringA
  letI := N.ringB
  letI := N.groundA
  letI := N.groundB
  letI := N.coverAlgebra
  letI := N.groundTower
  letI := c.coeffRing
  letI := N.refineEtale
  letI := c.nEtale
  letI := c.vEtale
  refine actualAffineRelativeNodeChartMapsOfSpec c.smoothing c.v (N.refine ≫ c.n) ?_
  rw [Category.assoc, ← c.projection_eq, ← Category.assoc, N.cover_eq,
    Category.assoc, N.ground_eq, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact (IsScalarTower.algebraMap_eq R N.A N.B).symm

end WP.AlgebraicGeometry.MarkedCurves
