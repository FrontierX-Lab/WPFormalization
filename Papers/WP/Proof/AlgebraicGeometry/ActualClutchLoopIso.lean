import Papers.WP.Proof.AlgebraicGeometry.ActualClutchLoopGeneric

/-! Isomorphisms preserving the glued node lift uniquely to the source curves. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop

variable {K : Type} [Field K] {X Y Z : Scheme.{0}} {g n : ℕ}
local notation "k" => Spec (CommRingCat.of K)
local notation "o" => IsLocalRing.closedPoint K
variable {B : Type} [CommRing B] [Algebra K B]
local notation:max "pt " A:max => Spec (CommRingCat.of A)
namespace Pinch

variable {q : X ⟶ pt K} {a b : pt K ⟶ X} (P : Pinch q a b)
variable {r : Z ⟶ pt K} {a' b' : pt K ⟶ Z} (Q : Pinch r a' b')
variable [IsAlgClosed K]

omit [IsAlgClosed K] in
private theorem noetherian [IsProper q] : IsNoetherian X := by
  let _ := LocallyOfFiniteType.isLocallyNoetherian q
  let _ := QuasiCompact.compactSpace_of_compactSpace q
  exact ⟨⟩

theorem horizontal (H : PrestableFieldFibre q g) (ha : a ≫ q = 𝟙 _) (hb : b ≫ q = 𝟙 _)
    (e : P.Y ≅ Q.Y) (he : e.hom P.origin = Q.origin) :
    ∃ u : X ⟶ Z, u ≫ Q.m = P.m ≫ e.hom := by
  let _ := H.proper
  let _ : IsNoetherian X := noetherian (q := q)
  let _ := atWorstNodal_isReduced _ H.nodal
  apply Q.lift q
  · intro y hy
    exact P.generic_off H.nodal ha hb y (e.hom.isOpenEmbedding.injective (hy.trans he.symm))
  exact fun x hx => P.fibre_smooth (e.hom.isOpenEmbedding.injective (hx.trans he.symm))

theorem trivial (H : PrestableFieldFibre q g) (ha : a ≫ q = 𝟙 _) (hb : b ≫ q = 𝟙 _)
    (u : X ⟶ X) (hu : u ≫ P.m = P.m) : u = 𝟙 _ := by
  let _ := H.proper
  let _ : IsNoetherian X := noetherian (q := q)
  let _ := atWorstNodal_isReduced _ H.nodal
  exact P.lift_unique H.nodal ha hb u hu

theorem iso_lift (H : PrestableFieldFibre q g) (ha : a ≫ q = 𝟙 _) (hb : b ≫ q = 𝟙 _)
    (L : PrestableFieldFibre r n) (ha' : a' ≫ r = 𝟙 _) (hb' : b' ≫ r = 𝟙 _)
    (e : P.Y ≅ Q.Y) (he : e.hom P.origin = Q.origin) :
    ∃! u : X ≅ Z, u.hom ≫ Q.m = P.m ≫ e.hom := by
  have hi : e.symm.hom Q.origin = P.origin := by
    rw [← he,Iso.symm_hom,← Scheme.Hom.comp_apply,e.hom_inv_id]
    rfl
  obtain ⟨u,hu⟩ := P.horizontal Q H ha hb e he
  obtain ⟨v,hv⟩ := Q.horizontal P L ha' hb' e.symm hi
  have huv (t : X ⟶ Z) (ht : t ≫ Q.m = P.m ≫ e.hom) : t ≫ v = 𝟙 _ := by
    apply P.trivial H ha hb
    rw [Category.assoc,hv,← Category.assoc,ht,Category.assoc,Iso.symm_hom,e.hom_inv_id,
      Category.comp_id]
  have hvu : v ≫ u = 𝟙 _ := by
    apply Q.trivial L ha' hb'
    rw [Category.assoc,hu,← Category.assoc,hv,Category.assoc,Iso.symm_hom,e.inv_hom_id,
      Category.comp_id]
  refine ⟨⟨u,v,huv u hu,hvu⟩,hu,?_⟩
  intro w hw
  apply Iso.ext
  change w.hom = u
  rw [← Category.id_comp u,← huv w.hom hw,Category.assoc,hvu,Category.comp_id]

end Pinch

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop
