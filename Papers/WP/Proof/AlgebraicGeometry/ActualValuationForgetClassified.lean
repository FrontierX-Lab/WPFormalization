import Papers.WP.Proof.AlgebraicGeometry.ActualValuationForgetReindex

/-! The first-step contraction on a valuation test reduces to the universal section. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract

open TopologicalSpace WP.Geometry WP.Geometry.ComponentStability
open SepTree.Cutting

local notation:max "pt " R:max => Spec (CommRingCat.of R)


open Detach
variable {S T X A B : Scheme.{0}} {K : Type} [Field K] {g : ℕ}

theorem Relation.of_iso {X' Y' : Scheme.{0}}
    {c : X ⟶ A} {d : X' ⟶ Y'} {a : pt K ⟶ X} {b : pt K ⟶ X'}
    (e : X ≅ X') (r : A ≅ Y') (he : e.hom ≫ d = c ≫ r.hom)
    (hm : a ≫ e.hom = b) (h : Relation d b) : Relation c a := by
  intro x z hx
  have hd : d (e.hom x) = d (e.hom z) := by
    change (e.hom ≫ d) x = (e.hom ≫ d) z
    rw [he, Scheme.Hom.comp_apply,Scheme.Hom.comp_apply,hx]
  rcases h _ _ hd with hz|⟨C,hC,hb,hx',hz⟩
  · exact Or.inl (e.hom.homeomorph.injective hz)
  have hi (w : X) : e.inv (e.hom w) = w := by
    rw [← Scheme.Hom.comp_apply,e.hom_inv_id]
    rfl
  rw [← hm] at hb
  exact Or.inr ⟨_,hC.image e.inv e.inv.continuous.continuousOn,⟨_,hb,hi _⟩,
    ⟨_,hx',hi x⟩,⟨_,hz,hi z⟩⟩

abbrev Aut {Z W : Scheme.{0}} (r : Z ⟶ W) :=
  MarkedFamilyIso r r (Fin.elim0 : Fin 0 → (W ⟶ Z)) Fin.elim0

theorem retained_iso {D : PointedPrestableFamily S g 1} {y : pt K ⟶ S}
    (e : pullback D.projection y ≅ X) {r : X ⟶ pt K}
    (he : e.hom ≫ r = pullback.snd D.projection y)
    (h : Retained y D) : Finite (Aut r) := by
  let _ : Finite (MarkedFamilyIso (pullback.snd D.projection y) (pullback.snd D.projection y)
    (fun t : Fin 0 => fibreMarks D y t.succ) (fun t : Fin 0 => fibreMarks D y t.succ)) := h
  let M : MarkedFamilyIso (pullback.snd D.projection y) r
      (fun t : Fin 0 => fibreMarks D y t.succ) Fin.elim0 :=
    ⟨e,he,fun t => Fin.elim0 t⟩
  exact Finite.of_injective M.automorphismEquiv.symm M.automorphismEquiv.symm.injective

theorem classified (D : StableMarkedCurveFamily S g 1) (E : StableMarkedCurveFamily T g 0)
    (t : S ⟶ T) (d : A ⟶ E.prestable.curve) (b : T ⟶ A)
    (hb : b ≫ d ≫ E.prestable.projection = 𝟙 _)
    (u : D.prestable.curve ⟶ pullback (d ≫ E.prestable.projection) t) [IsIso u]
    (hu : u ≫ pullback.snd (d ≫ E.prestable.projection) t = D.prestable.projection)
    (hm : D.prestable.marks 0 ≫ u = sec t hb)
    (hs : Surjective (actualContractionBaseChange d E.prestable.projection t))
    (hd : ∀ {W : Scheme.{0}} (m : pullback (d ≫ E.prestable.projection) t ⟶ W),
      (∀ x z, actualContractionBaseChange d E.prestable.projection t x =
        actualContractionBaseChange d E.prestable.projection t z → m x = m z) →
      ∃! v, actualContractionBaseChange d E.prestable.projection t ≫ v = m)
    (hr : ∀ (L : Type) [Field L] [IsAlgClosed L] (z : pt L ⟶ T),
      Relation (actualContractionBaseChange d E.prestable.projection z) (sec z hb))
    (y : pt K ⟶ S)
    (he : Finite (Aut (pullback.snd (d ≫ E.prestable.projection) (y ≫ t))) →
      IsIso (actualContractionBaseChange d E.prestable.projection (y ≫ t))) : Step y D := by
  let q := E.prestable.projection
  let c := u ≫ actualContractionBaseChange d q t
  have hc := changed_over d q t u hu
  refine ⟨cartesianStableFamily E t,c,hc,inferInstance,fun t => Fin.elim0 t,?_,?_⟩
  · intro h
    let e := reindex d q t u hu y
    let _ := he (retained_iso e (reindex_over d q t u hu y) h)
    have eq : fibreMap y c hc = e.hom ≫ actualContractionBaseChange d q (y ≫ t) ≫
        (iteratedPullbackIso q t y).inv := by
      rw [← Category.assoc,show e.hom ≫ _ = _ from reindex_changed d q t u hu y,
        Category.assoc,Iso.hom_inv_id,Category.comp_id]
    change IsIso (fibreMap y c hc)
    rw [eq]
    infer_instance
  intro W f hf
  have hcomp := factor hc (D.prestable.section_eq 0) (fun L _ _ z =>
    Relation.of_iso (reindex d q t u hu z) (iteratedPullbackIso q t z)
      (reindex_changed d q t u hu z)
      (reindex_mark d q t u hu z (D.prestable.section_eq 0) hb hm) (hr L (z ≫ t))) f hf
  obtain ⟨v,hv,_⟩ := hd (inv u ≫ f) (by
    intro x z hx
    apply hcomp
    change (inv u ≫ u ≫ actualContractionBaseChange d q t) x =
      (inv u ≫ u ≫ actualContractionBaseChange d q t) z
    rw [IsIso.inv_hom_id_assoc]
    exact hx)
  exact ⟨v,by unfold c; rw [Category.assoc,hv,IsIso.hom_inv_id_assoc]⟩

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract
