import Papers.WP.Proof.AlgebraicGeometry.ActualContractionMarkedAutomorphism

/-! Keep the old marked points when descending automorphisms of an expansion. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Prestable
open Topology

namespace WP.AlgebraicGeometry.MarkedCurves

namespace SectionExpansion

variable {S X E : Scheme.{0}} {n : ℕ} (c : E ⟶ X) (q : X ⟶ S) (s : S ⟶ E)

abbrev SingleAut := MarkedFamilyIso (c ≫ q) (c ≫ q) (fun _ : Fin 1 => s) (fun _ => s)

theorem descend_finite (hQ : IsQuotientMap c) (hΓ : ∀ U, IsIso (c.app U))
    (hf : ∀ (d : SingleAut c q s) (x y : E), c x = c y →
      c (d.iso.hom x) = c (d.iso.hom y))
    (hk : ∀ d : SingleAut c q s, d.iso.hom ≫ c = c → d.iso = Iso.refl _)
    (u : Fin n → (S ⟶ X)) (v : Fin (n + 1) → (S ⟶ E))
    (hv : ∀ i : Fin n, v i.castSucc ≫ c = u i) (hs : v (Fin.last n) = s)
    [Finite (MarkedFamilyIso q q u u)] :
    Finite (MarkedFamilyIso (c ≫ q) (c ≫ q) v v) := by
  let A := MarkedFamilyIso (c ≫ q) (c ≫ q) v v
  let restrict (d : A) : SingleAut c q s :=
    ⟨d.iso, d.hom_over, fun _ => by rw [← hs]; exact d.marks _⟩
  have descend (d : A) :
      ∃ e : MarkedFamilyIso q q u u, c ≫ e.iso.hom = d.iso.hom ≫ c := by
    obtain ⟨e,he⟩ := actualContraction_markedAutomorphism_desc c q s hQ hΓ (restrict d) hf
    change c ≫ e.iso.hom = d.iso.hom ≫ c at he
    refine ⟨⟨e.iso, e.hom_over, fun i => ?_⟩, he⟩
    rw [← hv i, Category.assoc, he, ← Category.assoc, d.marks]
  choose pick hp using descend
  apply Finite.of_injective pick
  intro d e he
  have h : d.iso.hom ≫ c = e.iso.hom ≫ c := by rw [← hp, ← hp, he]
  have hz : (restrict (e.symm.trans d)).iso.hom ≫ c = c := by
    change (e.iso.inv ≫ d.iso.hom) ≫ c = c
    rw [Category.assoc, h, ← Category.assoc, e.iso.inv_hom_id, Category.id_comp]
  have ht := congrArg Iso.hom (hk _ hz)
  change e.iso.inv ≫ d.iso.hom = 𝟙 _ at ht
  apply MarkedFamilyIso.ext_iso
  apply Iso.ext
  have hm := congrArg (e.iso.hom ≫ ·) ht
  rwa [← Category.assoc, e.iso.hom_inv_id, Category.id_comp, Category.comp_id] at hm

end SectionExpansion

end WP.AlgebraicGeometry.MarkedCurves
