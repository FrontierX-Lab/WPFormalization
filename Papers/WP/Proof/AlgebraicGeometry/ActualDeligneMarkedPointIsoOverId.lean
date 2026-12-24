import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneMarkedIdentityCoefficient

/-! Identify the actual marked cotangent comparison as the same conormal map over the identity. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.IntrinsicConormalMatching.Coherence Sections

variable {S : Scheme.{0}} {g n : ℕ} {F G : StableMarkedCurveFamily S g n}
    (e : F ≅ G) (i : Fin n)

def overId : (Scheme.Modules.pullback (𝟙 S)).obj (markedCotangent F i) ≅ markedCotangent G i :=
  (Scheme.Modules.pullbackId S).app _ ≪≫ stableMarkedCotangent_iso e.hom i

private theorem same_map {X Y : Scheme.{0}} (u : S ⟶ X) (v : S ⟶ Y) (p q : Y ⟶ X)
    (h : v ≫ p = 𝟙 _ ≫ u) (k : v ≫ q = 𝟙 _ ≫ u) (hp : p = q) :
    conormalMap u v p (𝟙 _) h = conormalMap u v q (𝟙 _) k := by
  subst q
  rfl

theorem overId_hom :
    (overId e i).hom =
      conormalMap (F.prestable.marks i) (G.prestable.marks i) e.inv.iso.hom (𝟙 _)
        ((e.inv.marks i).trans (Category.id_comp _).symm) := by
  have hD : e.inv.iso.hom = e.hom.iso.inv := by
    apply (cancel_mono e.hom.iso.hom).mp
    have h := congrArg (fun f => f.iso.hom) e.inv_hom_id
    change e.inv.iso.hom ≫ e.hom.iso.hom = 𝟙 _ at h
    exact h.trans e.hom.iso.inv_hom_id.symm
  let u := F.prestable.marks i
  let v := G.prestable.marks i
  have hk : v ≫ e.hom.iso.inv = 𝟙 _ ≫ u :=
    (e.hom.symm.marks i).trans (Category.id_comp _).symm
  let p := (Scheme.Modules.pullbackId S).app (markedCotangent F i)
  change p.hom ≫ p.inv ≫ conormalMap u v e.hom.iso.inv (𝟙 _) hk = _
  rw [Iso.hom_inv_id_assoc]
  exact same_map _ _ _ _ _ _ hD.symm

theorem overId_coefficient (x : unit S ≅ markedCotangent F i) (y : unit S ≅ markedCotangent G i) :
    unitIsoCoefficient (framePullback (𝟙 _) x ≪≫ overId e i ≪≫ y.symm) =
      unitIsoCoefficient (x ≪≫ stableMarkedCotangent_iso e.hom i ≪≫ y.symm) := by
  apply identity_coefficient x _ _ _ y
  exact ((Scheme.Modules.pullbackId S).app _).inv_hom_id_assoc _

end WP.AlgebraicGeometry.MarkedCurves.Deligne
