import Papers.WP.Proof.AlgebraicGeometry.ActualPencilSliceCut

/-! Tangent coordinates selected on the parameter space of marked curves. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped DualNumber

namespace WP.AlgebraicGeometry.MarkedCurves.PencilSlice


variable {R S : Type} [CommRing R] [CommRing S] {ι : Type}
    (a b : R →+* S) (d : S →+* R)
    (ha : d.comp a = RingHom.id R) (hb : d.comp b = RingHom.id R)
    (y : ι → R) (r : S)

/-- Infinitesimal uniqueness for a slice is required only at the identity
of the self-comparison. No rigidity at other isomorphisms is presumed. -/
def Adjustment {P Y Z : Scheme.{0}} (l m : P ⟶ Y) (e : Y ⟶ P) (k : Z ⟶ Y) : Prop :=
  ∀ {A : Type} [CommRing A] (I : Ideal A), I ^ 2 = ⊥ →
    ∀ (s : Spec (CommRingCat.of A) ⟶ Y) (z : Spec (CommRingCat.of (A ⧸ I)) ⟶ Z),
      z ≫ k = sp (Ideal.Quotient.mk I) ≫ s →
      ∃! u : Spec (CommRingCat.of A) ⟶ P,
        u ≫ l = s ∧ sp (Ideal.Quotient.mk I) ≫ u = z ≫ k ≫ e ∧
          ∃ t : Spec (CommRingCat.of A) ⟶ Z, t ≫ k = u ≫ m

include ha hb in
theorem adjust_ring (C : Cut y (d r))
    (he : ((algebraMap S (Localization.Away r)).comp
      (MvPolynomial.eval₂Hom a (b ∘ y))).Etale)
    {A : Type} [CommRing A] (I : Ideal A) (hI : I ^ 2 = ⊥)
    (s : R →+* A) (z : C.B →+* A ⧸ I)
    (hz : z.comp C.k = (Ideal.Quotient.mk I).comp s) :
    ∃! u : S →+* A, u.comp a = s ∧ (Ideal.Quotient.mk I).comp u = (z.comp C.k).comp d ∧
      ∃ t : C.B →+* A, t.comp C.k = u.comp b := by
  let p := (z.comp C.k).comp d
  let q := Ideal.Quotient.mk I
  have hp : p.comp a = q.comp s := by
    rw [show p = _ from rfl, RingHom.comp_assoc, ha, RingHom.comp_id, hz]
  have hp' : p.comp b = z.comp C.k := by
    rw [show p = _ from rfl, RingHom.comp_assoc, hb, RingHom.comp_id]
  have hy (i : ι) : p ((b ∘ y) i) = q 0 := by
    change (p.comp b) (y i) = _
    rw [hp', RingHom.comp_apply, C.zero, map_zero, map_zero]
  obtain ⟨u, ⟨hu, hq, hv⟩, huniq⟩ := etale_away_coordinates a I hI s p (b ∘ y) r he
    (C.unit.map z) hp (fun _ => 0) hy
  have hr : IsUnit ((u.comp b) (d r)) := by
    apply (IsNilpotent.isUnit_quotient_mk_iff (show IsNilpotent I from ⟨2, hI⟩)).mp
    change IsUnit ((q.comp (u.comp b)) (d r))
    rw [← RingHom.comp_assoc, hq, hp']
    exact C.unit.map z
  refine ⟨u, ⟨hu, hq, C.lift _ hv hr⟩, ?_⟩
  rintro u' ⟨hu', hq', t, ht⟩
  refine huniq u' ⟨hu', hq', fun i => ?_⟩
  change (u'.comp b) (y i) = _
  rw [← ht, RingHom.comp_apply, C.zero, map_zero]

include ha hb in
theorem adjust (C : Cut y (d r))
    (he : ((algebraMap S (Localization.Away r)).comp
      (MvPolynomial.eval₂Hom a (b ∘ y))).Etale) :
    Adjustment (sp a) (sp b) (sp d) (sp C.k) := by
  intro A _ I hI s z hz
  obtain ⟨s, rfl⟩ := Spec.map_surjective s
  obtain ⟨z, rfl⟩ := Spec.map_surjective z
  change sp z.hom ≫ sp C.k = sp _ ≫ sp s.hom at hz
  rw [← sp_comp, ← sp_comp] at hz
  obtain ⟨u, ⟨hu, hq, t, ht⟩, huniq⟩ :=
    adjust_ring a b d ha hb y r C he I hI s.hom z.hom (sp_inj hz)
  refine ⟨sp u, ⟨?_, ?_, sp t, ?_⟩, ?_⟩
  · rw [← sp_comp, hu]; rfl
  · rw [← sp_comp, hq, sp_comp, sp_comp, Category.assoc]; rfl
  · rw [← sp_comp, ht, sp_comp]
  rintro v ⟨hv, hq', w, hw⟩
  obtain ⟨v, rfl⟩ := Spec.map_surjective v
  obtain ⟨w, rfl⟩ := Spec.map_surjective w
  change sp v.hom = _
  apply congrArg sp
  refine huniq v.hom ⟨sp_inj ?_, sp_inj ?_, w.hom, sp_inj ?_⟩
  · rw [sp_comp]; exact hv
  · rw [sp_comp, sp_comp, sp_comp, Category.assoc]; exact hq'
  rw [sp_comp, sp_comp]
  exact hw

end WP.AlgebraicGeometry.MarkedCurves.PencilSlice
