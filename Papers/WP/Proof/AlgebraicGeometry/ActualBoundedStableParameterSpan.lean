import Papers.WP.Proof.AlgebraicGeometry.ActualBoundedPencilParameterFibre
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilStableCover

/-! Preserving the bound through ordered marks, genus and the stable locus. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

open PencilLift


open StableMarkedFamilyOver PrestableLog

variable {g n : ℕ}
local notation "U" => Spec (CommRingCat.of ℂ)

theorem exists_boundedOrderedFibre {g n : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of ℂ)) g n)
    (hr : 2 < 2 * g + n) :
    ∃ (m r : ℕ) (b : Spec (CommRingCat.of ℂ) ⟶ (ordered m r n).base)
      (v : F.prestable.curve ⟶ (ordered m r n).total),
      m ≤ 1 + (2 * g + 2) * (2 * g + n) ∧
      b ≫ (ordered m r n).down ≫ Spec.algebraMap ℂ (param m r) = 𝟙 _ ∧
      IsPullback v F.prestable.projection (ordered m r n).projection b ∧
      ∀ i, F.prestable.marks i ≫ v = b ≫ (ordered m r n).mark i := by
  obtain ⟨m,r,t,a,hR,ha⟩ := exists_boundedStableFibre F hr
  obtain ⟨b,v,hb,_,hv,hm⟩ := (ordered m r n).mark_pullback _ _ F.prestable.section_eq a _ ha
  refine ⟨m,r,b,v,hR,?_,hv,hm⟩
  rw [← Category.assoc, hb, Spec.algebraMap, ← Spec.map_comp]
  have ht : t.toRingHom.comp (algebraMap ℂ (param m r)) = RingHom.id ℂ :=
    RingHom.ext fun x => (t.commutes x).trans rfl
  rw [← CommRingCat.ofHom_comp, ht, CommRingCat.ofHom_id, Spec.map_id]

theorem exists_boundedPointedFibre (F : StableMarkedCurveFamily U g n) (hr : 2 < 2 * g + n) :
    ∃ (m r : ℕ) (b : U ⟶ (pointedOpen m r n).toScheme)
      (v : F.prestable.curve ⟶ Pointed.total m r n),
      m ≤ 1 + (2 * g + 2) * (2 * g + n) ∧
      b ≫ (pointedOpen m r n).ι ≫ orderedMap m r n = 𝟙 U ∧
      IsPullback v F.prestable.projection (Pointed.proj m r n) b ∧
      ∀ i, F.prestable.marks i ≫ v = b ≫ Pointed.mark m r n i := by
  obtain ⟨m,r,b,v,hR,hb,hv,hm⟩ := exists_boundedOrderedFibre F hr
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
  refine ⟨m,r,t,a,hR,?_,?_,fun i => ?_⟩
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

theorem exists_boundedPrestableFibre (F : StableMarkedCurveFamily U g n) (hr : 2 < 2 * g + n) :
    ∃ (m : ℕ) (b : U ⟶ (pointedOpen m g n).toScheme)
      (v : F.prestable.curve ⟶ (Pointed.prestable m g n).curve),
      m ≤ 1 + (2 * g + 2) * (2 * g + n) ∧
      b ≫ (pointedOpen m g n).ι ≫ orderedMap m g n = 𝟙 U ∧
      IsPullback v F.prestable.projection (Pointed.prestable m g n).projection b ∧
      ∀ i, F.prestable.marks i ≫ v = b ≫ (Pointed.prestable m g n).marks i := by
  obtain ⟨m,r,b,v,hR,hb,hv,hm⟩ := exists_boundedPointedFibre F hr
  let H := F.prestable
  let e := asIso (pullback.fst H.projection (𝟙 U))
  have he : e.hom ≫ H.projection = pullback.snd H.projection (𝟙 U) :=
    pullback.condition.trans (Category.comp_id _)
  have h := prestableFieldFibre_of_iso ((Pointed.prestable m r n).geometricFibres ℂ b)
    hv.isoPullback hv.isoPullback_hom_snd
  have eq : r = g := (prestableFieldFibre_of_iso h e he).genus.symm.trans
    (H.geometricFibres ℂ (𝟙 U)).genus
  subst r
  exact ⟨m,b,v,hR,hb,hv,hm⟩

theorem bounded_model_span (hr : 2 < 2 * g + n) (D : StableMarkedCurveFamily U g n) :
    ∃ m : ℕ, m ≤ 1 + (2 * g + 2) * (2 * g + n) ∧
      Nonempty (MarkedChartSpan (𝟙 U) (models hr m).ground D (models hr m).family U) := by
  obtain ⟨m,b,v,hR,hb,hv,hm⟩ := exists_boundedPrestableFibre D hr
  obtain ⟨t,a,ht,ha,hs⟩ :=
    lift_stable (Pointed.prestable m g n) (pointedMap m g n) hr D b v hv hm
  refine ⟨m, hR, ⟨⟨D.prestable.curve, D.prestable.projection, 𝟙 _, t, ?_, 𝟙 _, a,
    IsPullback.of_horiz_isIso ⟨by simp⟩, ha, D.prestable.marks, D.prestable.section_eq,
    fun i => by simp, hs⟩⟩⟩
  change 𝟙 U ≫ 𝟙 U = t ≫ (locus (Pointed.prestable m g n) (pointedMap m g n) hr).ι ≫
    pointedMap m g n
  rw [Category.id_comp, ← Category.assoc, ht]
  exact hb.symm

end WP.AlgebraicGeometry.MarkedCurves.PencilGrad
