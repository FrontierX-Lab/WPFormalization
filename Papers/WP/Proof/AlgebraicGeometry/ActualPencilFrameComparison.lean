import Papers.WP.Proof.AlgebraicGeometry.ActualPencilChartGlue
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilStandardTable

/-! Actual curves with affine frames and identical multiplication tables
have a unique comparison over the ground preserving the entire frame. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.MarkedCurves.PencilGrad

namespace WP.AlgebraicGeometry.MarkedCurves.PencilLift

variable {X Z : Scheme.{0}} {A D ι : Type} [CommRing A] [CommRing D]
    {q : X ⟶ Spec (CommRingCat.of A)} {P : Coordinates Z} {Q : Coordinates X}
    {d : ι → ℕ} {o : ι}

namespace Reduces

theorem refl (E : AffineFrame q Q d o) : Reduces (𝟙 X) E E := by
  have he (U : X.Opens) (x : Γ(X, U)) : Scheme.Hom.appLE (𝟙 X) U U le_rfl x = x :=
    ConcreteCategory.congr_hom
      ((Scheme.Hom.appLE_eq_app (𝟙 X) (U := U)).trans (Scheme.Hom.id_app U)) x
  exact ⟨⟨rfl, rfl, he _ _, he _ _⟩, fun _ => he _ _, fun _ => he _ _⟩

variable {i j : Z ⟶ X}

private theorem chart_ext {U : X.Opens} {V : Z.Opens}
    (hu : IsAffineOpen U) (hv : IsAffineOpen V) (hi : V ≤ i ⁻¹ᵁ U) (hj : V ≤ j ⁻¹ᵁ U)
    {g : Γ(X, U)} {x : ι → Γ(X, U)} (b : ChartBasis q g x)
    (h : i ≫ q = j ≫ q) (hg : i.appLE U V hi g = j.appLE U V hj g)
    (hx : ∀ t, i.appLE U V hi (x t) = j.appLE U V hj (x t)) : V.ι ≫ i = V.ι ≫ j := by
  have h₂ (a a' : Z ⟶ Spec (CommRingCat.of A)) (e : a = a') :
      a.appLE ⊤ V (by simp) = a'.appLE ⊤ V (by simp) := by subst a'; rfl
  have hc : affineGroundConstants q U ≫ i.appLE U V hi =
      affineGroundConstants q U ≫ j.appLE U V hj := by
    rw [affineGroundConstants, Category.assoc, Category.assoc, Scheme.Hom.appLE_comp_appLE,
      Scheme.Hom.appLE_comp_appLE, h₂ _ _ h]
  have he : i.appLE U V hi = j.appLE U V hj :=
    CommRingCat.hom_ext (b.ring_ext _ _ (fun t => ConcreteCategory.congr_hom hc t) hg hx)
  apply (cancel_epi hv.isoSpec.inv).mp
  rw [← Category.assoc, ← Category.assoc, hv.isoSpec_inv_ι, ← hu.SpecMap_appLE_fromSpec i hv hi,
    ← hu.SpecMap_appLE_fromSpec j hv hj, he]

theorem hom_ext {r : Z ⟶ Spec (CommRingCat.of D)} {B : AffineFrame r P d o}
    {E : AffineFrame q Q d o} (hi : Reduces i B E) (hj : Reduces j B E)
    (h : i ≫ q = j ≫ q) : i = j := by
  obtain ⟨a, ax, ay⟩ := hi
  obtain ⟨b, bx, by'⟩ := hj
  apply P.hom_ext
  · exact chart_ext Q.affineU P.affineU a.opensU.ge b.opensU.ge E.basisU h
      (a.coordU.trans b.coordU.symm) (fun t => (ax t).trans (bx t).symm)
  · exact chart_ext Q.affineV P.affineV a.opensV.ge b.opensV.ge E.basisV h
      (a.coordV.trans b.coordV.symm) (fun t => (ay t).trans (by' t).symm)

end Reduces

namespace AffineFrame

variable {r : Z ⟶ Spec (CommRingCat.of A)}

theorem iso_of_table [Finite ι] (B : AffineFrame r P d o) (E : AffineFrame q Q d o)
    (h : E.table = B.table) :
    ∃! e : Z ≅ X, e.hom ≫ q = r ∧ Reduces e.hom B E := by
  obtain ⟨u, hu, hU⟩ := (B.transfer E h).some.exists_map
  obtain ⟨v, hv, hV⟩ := (E.transfer B h.symm).some.exists_map
  have h₁ : u ≫ v = 𝟙 Z :=
    (hU.comp hV).hom_ext (Reduces.refl B) (by rw [Category.assoc, hv, hu, Category.id_comp])
  have h₂ : v ≫ u = 𝟙 X :=
    (hV.comp hU).hom_ext (Reduces.refl E) (by rw [Category.assoc, hu, hv, Category.id_comp])
  refine ⟨⟨u, v, h₁, h₂⟩, ⟨hu, hU⟩, ?_⟩
  intro e he
  exact Iso.ext (he.2.hom_ext hU (he.1.trans hu.symm))

theorem iso_of_point [Algebra ℂ A] {m g : ℕ} (B : AffineFrame r P (weight m g) none)
    (a : Table.Coord (weight m g) none →ₐ[ℂ] A) (h : B.point rfl = a) :
    ∃! e : Z ≅ curve a, e.hom ≫ ground a = r ∧ Reduces e.hom B (standardAffineFrame a) := by
  apply B.iso_of_table
  rw [standard_table, ← h]
  exact funext (B.point_apply rfl)

end AffineFrame

end WP.AlgebraicGeometry.MarkedCurves.PencilLift
