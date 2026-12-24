import Papers.WP.Proof.AlgebraicGeometry.ActualContractionMorphismDescent
import Papers.WP.Proof.AlgebraicGeometry.ActualContractionEpi
import Papers.WP.Proof.AlgebraicGeometry.MarkedStableFamilies

/-! Descent and cancellation of marked automorphisms along the actual contraction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open AlgebraicGeometry CategoryTheory Topology

namespace WP.AlgebraicGeometry.MarkedCurves

variable {E X S : Scheme.{0}} (c : E ⟶ X) (q : X ⟶ S) (s : S ⟶ E)

private abbrev MarkedAut := MarkedFamilyIso (c ≫ q) (c ≫ q) (fun _ : Fin 1 => s) (fun _ => s)
private abbrev OldAut := MarkedFamilyIso q q (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)

/-- Marked automorphisms descend to automorphisms of the same original curve
when they preserve the actual contraction point fibres. -/
theorem actualContraction_markedAutomorphism_desc
    (hQuot : IsQuotientMap c) (hApp : ∀ U, IsIso (c.app U)) (e : MarkedAut c q s)
    (hFibre : ∀ (d : MarkedAut c q s) (a b : E), c a = c b → c (d.iso.hom a) = c (d.iso.hom b)) :
    ∃ v : OldAut q, c ≫ v.iso.hom = e.iso.hom ≫ c := by
  let : Epi c := actualContraction_epi_of_surjective_sections c hQuot.surjective hApp
  obtain ⟨v, hv⟩ := actualContraction_exists_morphism_desc c hQuot hApp (e.iso.hom ≫ c) (hFibre e)
  obtain ⟨w, hw⟩ := actualContraction_exists_morphism_desc c hQuot hApp (e.iso.inv ≫ c) (hFibre e.symm)
  have hvw : v ≫ w = 𝟙 _ := (cancel_epi c).mp (by
    rw [← Category.assoc, hv, Category.assoc, hw, ← Category.assoc, e.iso.hom_inv_id, Category.id_comp, Category.comp_id])
  have hwv : w ≫ v = 𝟙 _ := (cancel_epi c).mp (by
    rw [← Category.assoc, hw, Category.assoc, hv, ← Category.assoc, e.iso.inv_hom_id, Category.id_comp, Category.comp_id])
  have ho : v ≫ q = q := (cancel_epi c).mp (by rw [← Category.assoc, hv, Category.assoc, e.hom_over])
  exact ⟨⟨⟨v, w, hvw, hwv⟩, ho, fun j => Fin.elim0 j⟩, hv⟩

/-- A trivial actual contraction kernel gives finite marked automorphisms
from the same original stable fibre. -/
theorem actualContraction_finite_markedAutomorphism
    (hQuot : IsQuotientMap c) (hApp : ∀ U, IsIso (c.app U))
    (hFibre : ∀ (d : MarkedAut c q s) (a b : E), c a = c b → c (d.iso.hom a) = c (d.iso.hom b))
    (hKer : ∀ d : MarkedAut c q s, d.iso.hom ≫ c = c → d.iso = Iso.refl _)
    (hFin : Finite (OldAut q)) : Finite (MarkedAut c q s) := by
  let pick (d : MarkedAut c q s) := Classical.choose (actualContraction_markedAutomorphism_desc c q s hQuot hApp d hFibre)
  have hp (d : MarkedAut c q s) : c ≫ (pick d).iso.hom = d.iso.hom ≫ c :=
    Classical.choose_spec (actualContraction_markedAutomorphism_desc c q s hQuot hApp d hFibre)
  apply Finite.of_injective pick
  intro e f h
  have hf : e.iso.hom ≫ c = f.iso.hom ≫ c := by rw [← hp e, ← hp f, h]
  let a := f.symm.trans e
  have ha : a.iso.hom ≫ c = c := by
    change (f.iso.inv ≫ e.iso.hom) ≫ c = c
    rw [Category.assoc, hf, ← Category.assoc, f.iso.inv_hom_id, Category.id_comp]
  have hA := congrArg Iso.hom (hKer a ha)
  change f.iso.inv ≫ e.iso.hom = 𝟙 _ at hA
  apply MarkedFamilyIso.ext_iso
  apply Iso.ext
  have hh := congrArg (f.iso.hom ≫ ·) hA
  rwa [← Category.assoc, f.iso.hom_inv_id, Category.id_comp, Category.comp_id] at hh

end WP.AlgebraicGeometry.MarkedCurves
