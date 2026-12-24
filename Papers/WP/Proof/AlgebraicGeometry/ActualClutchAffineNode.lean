import Papers.WP.Proof.AlgebraicGeometry.ActualClutchPinchCoordinate

/-! A rational intersection in a reduced affine union is a genuine node. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch

variable {K A B T : Type} [Field K] [CommRing A] [CommRing B] [CommRing T]

local notation "k" => Spec (CommRingCat.of K)
local notation "X" => Spec (CommRingCat.of A)
local notation "Y" => Spec (CommRingCat.of B)
local notation "Z" => Spec (CommRingCat.of T)
local notation "o" => IsLocalRing.closedPoint K

theorem alg_map [Algebra K A] [Algebra K B]
    (f : Y ⟶ X) (hf : f ≫ Spec.algebraMap K A = Spec.algebraMap K B) :
    ∃ φ : A →ₐ[K] B, Spec.map (CommRingCat.ofHom φ.toRingHom) = f := by
  obtain ⟨u, rfl⟩ := Spec.map_surjective f
  have hu : CommRingCat.ofHom (algebraMap K A) ≫ u = CommRingCat.ofHom (algebraMap K B) :=
    Spec.map_injective ((Spec.map_comp _ _).trans hf)
  exact ⟨{ u.hom with commutes' := fun x => ConcreteCategory.congr_hom hu x }, rfl⟩

theorem spec_node (p : X ⟶ k) (q : Y ⟶ k) (r : Z ⟶ k)
    [SmoothOfRelativeDimension 1 p] [SmoothOfRelativeDimension 1 q]
    (a : k ⟶ X) (b : k ⟶ Y) (ha : a ≫ p = 𝟙 _) (hb : b ≫ q = 𝟙 _)
    (i : X ⟶ Z) (j : Y ⟶ Z) (hi : i ≫ r = p) (hj : j ≫ r = q)
    (h : IsPushout a b i j) : Nonempty (NodeNeighbourhood r ((a ≫ i) o)) := by
  obtain ⟨p', rfl⟩ := Spec.map_surjective p
  obtain ⟨q', rfl⟩ := Spec.map_surjective q
  obtain ⟨r', rfl⟩ := Spec.map_surjective r
  let : Algebra K A := p'.hom.toAlgebra
  let : Algebra K B := q'.hom.toAlgebra
  let : Algebra K T := r'.hom.toAlgebra
  let : SmoothOfRelativeDimension 1 (Spec.algebraMap K A) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (Spec.map p'))
  let : SmoothOfRelativeDimension 1 (Spec.algebraMap K B) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (Spec.map q'))
  obtain ⟨f, rfl⟩ := alg_map (K := K) a (ha.trans (Spec.map_id _).symm)
  obtain ⟨g, rfl⟩ := alg_map (K := K) b (hb.trans (Spec.map_id _).symm)
  obtain ⟨u, rfl⟩ := alg_map (K := K) i hi
  obtain ⟨v, rfl⟩ := alg_map (K := K) j hj
  exact affine_node f g u v h

section Affine

theorem affine_union {M N U : Scheme.{0}} [IsAffine M] [IsAffine N] [IsAffine U]
    (p : M ⟶ k) (q : N ⟶ k) (r : U ⟶ k)
    [SmoothOfRelativeDimension 1 p] [SmoothOfRelativeDimension 1 q]
    (a : k ⟶ M) (b : k ⟶ N) (ha : a ≫ p = 𝟙 _) (hb : b ≫ q = 𝟙 _)
    (i : M ⟶ U) (j : N ⟶ U) (hi : i ≫ r = p) (hj : j ≫ r = q)
    (h : IsPushout a b i j) : Nonempty (NodeNeighbourhood r ((a ≫ i) o)) := by
  let e := M.isoSpec
  let d := N.isoSpec
  let c := U.isoSpec
  have : SmoothOfRelativeDimension 1 (e.inv ≫ p) :=
    inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (e.inv ≫ p))
  have : SmoothOfRelativeDimension 1 (d.inv ≫ q) :=
    inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (d.inv ≫ q))
  have h' : IsPushout (a ≫ e.hom) (b ≫ d.hom) (e.inv ≫ i ≫ c.hom) (d.inv ≫ j ≫ c.hom) :=
    h.of_iso (Iso.refl _) e d c (by simp) (by simp) (by simp) (by simp)
  obtain ⟨node⟩ := spec_node (e.inv ≫ p) (d.inv ≫ q) (c.inv ≫ r) _ _
    (by simp [ha]) (by simp [hb]) _ _ (by simp [hi]) (by simp [hj]) h'
  have hn := NodeNeighbourhood.transport c.symm r rfl node
  change NodeNeighbourhood r
    ((((a ≫ e.hom) ≫ (e.inv ≫ i ≫ c.hom)) ≫ c.inv) o) at hn
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc] at hn
  exact ⟨hn⟩

end Affine

end WP.AlgebraicGeometry.MarkedCurves.Clutch
