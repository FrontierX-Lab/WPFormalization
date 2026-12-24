import Papers.WP.Proof.AlgebraicGeometry.ActualPencilMarkDimension

/-! Fibre dimension and the tangent formula at an arbitrary complex point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.AtlasDimension

local notation "K" => Spec (CommRingCat.of ℂ)

variable {T S R V W U A : Scheme.{0}} {g n : ℕ} {q : T ⟶ K} {p : S ⟶ K} {r : R ⟶ K}
    {G : StableMarkedCurveFamily T g n} {F : StableMarkedCurveFamily S g n}
    {H : StableMarkedCurveFamily R g n}

open StableMarkedFamilyOver TopologicalSpace

open PencilSlice NodalFreshMark


open Module
namespace AtDim

variable {f : S ⟶ T} {a : K ⟶ S} {d e : ℕ}

theorem fibre [Smooth f] (b : K ⟶ T) (h : a ≫ f = b)
    {v : U ⟶ S} {g : U ⟶ K} (sq : IsPullback v g f b)
    (hd : SmoothOfRelativeDimension d g) : AtDim f a d := by
  obtain ⟨V, m, hx, hv⟩ :=
    actualSmooth_exists_fixedRelativeDimensionNeighbourhood f (a (IsLocalRing.closedPoint ℂ))
  obtain ⟨y, hy⟩ := lift V.ι a ⟨_, hx⟩ rfl
  have hm : AtDim f a m := ⟨_, V.ι, y, hy, inferInstance, hv⟩
  let t := sq.lift a (𝟙 _) (h.trans (Category.id_comp _).symm)
  have ht : t ≫ v = a := sq.lift_fst _ _ _
  obtain ⟨Y, j, u, _, hj, hu⟩ := baseChange sq t (by rw [ht]; exact hm : AtDim f (t ≫ v) m)
  have hk : SmoothOfRelativeDimension d (j ≫ g) := by rw [← zero_add d]; infer_instance
  have he := smoothRelativeDimension_eq_of_nonempty (j ≫ g) (u (IsLocalRing.closedPoint ℂ))
    m d hu hk
  exact he ▸ hm

theorem scalar {B : Type} [CommRing B] [Algebra ℂ B] [Algebra.FiniteType ℂ B]
    (k : S ⟶ Spec (CommRingCat.of B)) (w : B →ₐ[ℂ] ℂ) (hw : a ≫ k = sp w.toRingHom)
    (h : AtDim k a d) (h' : AtDim (k ≫ Spec.algebraMap ℂ B) a e) :
    e = finrank ℂ (tangent (algebraMap ℂ B) w.toRingHom) + d := by
  obtain ⟨U, j, y, hj, ho, hs⟩ := h
  obtain ⟨V, l, x, hl, hu, ht⟩ := h'
  let z := pullback.lift y x (hj.trans hl.symm)
  obtain ⟨A, i, hi, t, ht'⟩ := Scheme.exists_Spec_apply_eq (z (IsLocalRing.closedPoint ℂ))
  obtain ⟨v, hv⟩ := lift i z t ht'
  let m := i ≫ pullback.fst j l ≫ j
  have hm : v ≫ m = a := by
    rw [← Category.assoc, hv, ← Category.assoc, pullback.lift_fst, hj]
  let b := (Spec.preimage (m ≫ k)).hom
  let u := (Spec.preimage v).hom
  have hb : sp b = m ≫ k := Spec.map_preimage _
  have hu' : sp u = v := Spec.map_preimage _
  have hd : SmoothOfRelativeDimension d (sp b) := by
    rw [hb, ← zero_add d]
    change SmoothOfRelativeDimension (0 + d) ((i ≫ pullback.fst j l ≫ j) ≫ k)
    rw [Category.assoc, Category.assoc, ← Category.assoc i]
    infer_instance
  have he : SmoothOfRelativeDimension e (sp (b.comp (algebraMap ℂ B))) := by
    rw [sp_comp, hb, Category.assoc, ← zero_add e]
    change SmoothOfRelativeDimension (0 + e)
      ((i ≫ pullback.fst j l ≫ j) ≫ k ≫ Spec.algebraMap ℂ B)
    rw [pullback.condition, Category.assoc, Category.assoc, ← Category.assoc i]
    infer_instance
  have hwu : u.comp b = w.toRingHom := by
    apply sp_inj
    rw [sp_comp, hu', hb, ← Category.assoc, hm, hw]
  have : Module.Finite ℂ (tangent (algebraMap ℂ B) (u.comp b)) :=
    tangent_finite _ _ (RingHom.id ℂ) rfl
  have h₁ := Tangent.relative (algebraMap ℂ B) b u
    ((HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension d)).mp hd)
  rw [hwu] at h₁
  exact (tangent_dimension_of_smooth (n := e) _ _).symm.trans h₁

end AtDim


end WP.AlgebraicGeometry.MarkedCurves.AtlasDimension
