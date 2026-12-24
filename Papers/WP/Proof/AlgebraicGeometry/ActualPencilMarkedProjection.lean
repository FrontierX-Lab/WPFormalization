import Papers.WP.Proof.AlgebraicGeometry.ActualPencilStableMaps
import Papers.WP.Proof.AlgebraicGeometry.ActualStableSmoothClassifyingChart

/-! Recover a prescribed table as the projection of a marked stable parameter. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory IsLocalRing TopologicalSpace
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

open CategoryTheory.Limits StableMarkedFamilyOver PrestableLog

local notation "U" => Spec (CommRingCat.of ℂ)
variable {g n m : ℕ} (F : StableMarkedCurveFamily U g n) (a₀ : param m g →ₐ[ℂ] ℂ)
    (e : F.prestable.curve ≅ curve a₀) (he₀ : e.hom ≫ ground a₀ = F.prestable.projection)
local notation "τ" => Spec.map (CommRingCat.ofHom a₀.toRingHom)

theorem table_over : τ ≫ Spec.algebraMap ℂ (param m g) = 𝟙 U := by
  rw [Spec.algebraMap, ← Spec.map_comp]
  have ht : a₀.toRingHom.comp (algebraMap ℂ (param m g)) = RingHom.id ℂ :=
    RingHom.ext fun x => (a₀.commutes x).trans rfl
  rw [← CommRingCat.ofHom_comp, ht, CommRingCat.ofHom_id, Spec.map_id]

include he₀ in
theorem pointed_projection :
    ∃ (b : U ⟶ (pointedOpen m g n).toScheme)
      (v : F.prestable.curve ⟶ Pointed.total m g n),
      b ≫ (pointedOpen m g n).ι ≫ (ordered m g n).down = τ ∧
      IsPullback v F.prestable.projection (Pointed.proj m g n) b ∧
      ∀ i, F.prestable.marks i ≫ v = b ≫ Pointed.mark m g n i := by
  obtain ⟨v₀,hv₀⟩ := actual_fibre m g a₀
  have hs : IsPullback (e.hom ≫ v₀) F.prestable.projection (family m g) τ := by
    refine hv₀.of_iso e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp) ?_ (by simp) (by simp)
    rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, ← he₀, Iso.inv_hom_id_assoc]
  obtain ⟨b,v,hb',_,hv,hm⟩ := (ordered m g n).mark_pullback _ _ F.prestable.section_eq _ _ hs
  have hb : b ≫ (ordered m g n).down ≫ Spec.algebraMap ℂ (param m g) = 𝟙 U := by
    rw [← Category.assoc, hb', table_over]
  let D := ordered m g n
  let W := pointedOpen m g n
  have he : b ≫ D.down ≫ Spec.algebraMap ℂ (param m g) = 𝟙 U := hb
  have ha0 := hv.paste_horiz (IsPullback.of_hasPullback (family m g) D.down)
  have hn : AtWorstNodal (pullback.snd (family m g) (b ≫ D.down)) :=
    atWorstNodal_transport ha0.isoPullback _ ha0.isoPullback_hom_snd
      (actualStableGeometricFamily_atWorstNodal F)
  have hc : D.down (b (IsLocalRing.closedPoint ℂ)) ∈ nodalBase m g :=
    (mem_actualProperFibreContainedOpen _ _ _).mpr (nodal_chart_at_rational_fibre
      (family m g) (Spec.algebraMap ℂ (param m g)) ((Category.assoc _ _ _).trans he) hn)
  have h : Set.range b ⊆ Set.range W.ι := by
    rintro _ ⟨x,rfl⟩
    have hx : x = IsLocalRing.closedPoint ℂ := Subsingleton.elim _ _
    subst x
    exact ⟨⟨_, ⟨in_mark_open (orderedMap m g n) hb hv D.mark D.mark_section
      F.prestable.marks hm F.prestable.disjoint F.prestable.smoothMarks, hc⟩⟩,rfl⟩
  let t := IsOpenImmersion.lift W.ι b h
  have ht : t ≫ W.ι = b := IsOpenImmersion.lift_fac W.ι b h
  let q := F.prestable.projection
  let a : F.prestable.curve ⟶ Pointed.total m g n :=
    pullback.lift (q ≫ t) v (by rw [Category.assoc, ht, hv.w])
  have ha : a ≫ Pointed.proj m g n = q ≫ t := pullback.lift_fst _ _ _
  have ha' : a ≫ pullback.snd W.ι D.projection = v := pullback.lift_snd _ _ _
  refine ⟨t,a,?_,?_,fun i => ?_⟩
  · rw [← Category.assoc, ht]
    exact hb'
  · apply IsPullback.of_right _ ha (IsPullback.of_hasPullback W.ι D.projection).flip
    rw [ha', ht]
    exact hv
  · apply pullback.hom_ext
    · change (F.prestable.marks i ≫ a) ≫ Pointed.proj m g n =
        (t ≫ Pointed.mark m g n i) ≫ Pointed.proj m g n
      rw [Category.assoc, Category.assoc, ha, Pointed.section_eq, ← Category.assoc,
        F.prestable.section_eq, Category.id_comp, Category.comp_id]
    · rw [Category.assoc, ha', hm, Category.assoc, Pointed.mark, actualScalarSection_snd,
        ← Category.assoc, ht]

include he₀ in
theorem marked_projection (hr : 2 < 2 * g + n) :
    ∃ u : U ⟶ (models hr m).base,
      u ≫ (models hr m).ground = 𝟙 U ∧
      Nonempty (F ⟶ cartesianStableFamily (models hr m).family u) ∧
      u ≫ baseTable hr m = τ := by
  obtain ⟨b,v,hb,hv,hm⟩ := pointed_projection F a₀ e he₀
  obtain ⟨u,a,ht,ha,hs⟩ :=
    lift_stable (Pointed.prestable m g n) (pointedMap m g n) hr F b v hv hm
  have h : u ≫ baseTable hr m = τ := by
    rw [baseTable,inclusion,Category.assoc,← Category.assoc,ht,hb]
  refine ⟨u,?_,⟨FreshMark.toMarkedIso (G := F) (F := (models hr m).family) ha hs⟩,h⟩
  rw [table_ground, ← Category.assoc, h, table_over]

end WP.AlgebraicGeometry.MarkedCurves.PencilGrad
