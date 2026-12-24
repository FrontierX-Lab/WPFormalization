import Papers.WP.Proof.AlgebraicGeometry.ActualPencilPointedNodalOpen

/-! Every complex stable marked curve occurs in the nodal open. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

variable {S X Y : Scheme.{0}} {p : X ⟶ S} {n : ℕ}

open WP.Geometry.Prestable
variable {g n : ℕ}
local notation "U" => Spec (CommRingCat.of ℂ)



theorem exists_pointedFibre (F : StableMarkedCurveFamily U g n) (hr : 2 < 2 * g + n) :
    ∃ (m r : ℕ) (b : U ⟶ (pointedOpen m r n).toScheme)
      (v : F.prestable.curve ⟶ Pointed.total m r n),
      b ≫ (pointedOpen m r n).ι ≫ orderedMap m r n = 𝟙 U ∧
      IsPullback v F.prestable.projection (Pointed.proj m r n) b ∧
      ∀ i, F.prestable.marks i ≫ v = b ≫ Pointed.mark m r n i := by
  obtain ⟨m,r,b,v,hb,hv,hm⟩ := exists_orderedFibre F hr
  let D := ordered m r n
  let W := pointedOpen m r n
  have he : b ≫ D.down ≫ Spec.algebraMap ℂ (param m r) = 𝟙 U := hb
  have ha0 := hv.paste_horiz (IsPullback.of_hasPullback (family m r) D.down)
  have hn : AtWorstNodal (pullback.snd (family m r) (b ≫ D.down)) :=
    atWorstNodal_transport ha0.isoPullback _ ha0.isoPullback_hom_snd
      (actualStableGeometricFamily_atWorstNodal F)
  have hc : D.down (b (IsLocalRing.closedPoint ℂ)) ∈ nodalBase m r :=
    (mem_actualProperFibreContainedOpen _ _ _).mpr (nodal_chart_at_rational_fibre
      (family m r) (Spec.algebraMap ℂ (param m r)) ((Category.assoc _ _ _).trans he) hn)
  have h : Set.range b ⊆ Set.range W.ι := by
    rintro _ ⟨x,rfl⟩
    have hx : x = IsLocalRing.closedPoint ℂ := Subsingleton.elim _ _
    subst x
    exact ⟨⟨_, ⟨in_mark_open (orderedMap m r n) hb hv D.mark D.mark_section
      F.prestable.marks hm F.prestable.disjoint F.prestable.smoothMarks, hc⟩⟩,rfl⟩
  let t := IsOpenImmersion.lift W.ι b h
  have ht : t ≫ W.ι = b := IsOpenImmersion.lift_fac W.ι b h
  let q := F.prestable.projection
  let a : F.prestable.curve ⟶ Pointed.total m r n :=
    pullback.lift (q ≫ t) v (by rw [Category.assoc, ht, hv.w])
  have ha : a ≫ Pointed.proj m r n = q ≫ t := pullback.lift_fst _ _ _
  have ha' : a ≫ pullback.snd W.ι D.projection = v := pullback.lift_snd _ _ _
  refine ⟨m,r,t,a,?_,?_,fun i => ?_⟩
  · rw [← Category.assoc, ht]
    exact hb
  · apply IsPullback.of_right _ ha (IsPullback.of_hasPullback W.ι D.projection).flip
    rw [ha', ht]
    exact hv
  · apply pullback.hom_ext
    · change (F.prestable.marks i ≫ a) ≫ Pointed.proj m r n =
        (t ≫ Pointed.mark m r n i) ≫ Pointed.proj m r n
      rw [Category.assoc, Category.assoc, ha, Pointed.section_eq, ← Category.assoc,
        F.prestable.section_eq, Category.id_comp, Category.comp_id]
    · rw [Category.assoc, ha', hm, Category.assoc, Pointed.mark, actualScalarSection_snd,
        ← Category.assoc, ht]


end WP.AlgebraicGeometry.MarkedCurves.PencilGrad
