import Papers.WP.Proof.AlgebraicGeometry.ActualRationalLocalCompletionEtale
import Papers.WP.Proof.AlgebraicGeometry.ActualNodeGroundFieldBaseChange

/-! Two comparisons on the original completions give a common actual étale
neighborhood of a rational point and the original nodal origin. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.Geometry.NodeAlgebra WP.Geometry.NodeBranchFinite

namespace WP.AlgebraicGeometry

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    (a : R →ₐ[K] S) (b : CoordinateRing K →ₐ[K] S) (ρ : S →ₐ[K] K)

private abbrev ground (T : Type) [CommRing T] [Algebra K T] :=
  Spec.map (CommRingCat.ofHom (algebraMap K T))

private abbrev map {T U : Type} [CommRing T] [CommRing U] (f : T →+* U) :=
  Spec.map (CommRingCat.ofHom f)

private abbrev completionAt {T : Type} [CommRing T] [Algebra K T] (f : T →ₐ[K] S) :=
  adicCompletionMap_of_map_le f.toRingHom (RingHom.ker (ρ.comp f).toRingHom)
    (RingHom.ker ρ.toRingHom) (Ideal.map_le_iff_le_comap.mpr le_rfl)

private theorem map_comp {T U V : Type} [CommRing T] [CommRing U] [CommRing V]
    (f : T →+* U) (g : U →+* V) : map (g.comp f) = map g ≫ map f :=
  Spec.map_comp _ _

private theorem map_over_ground {T : Type} [CommRing T] [Algebra K T] (f : T →ₐ[K] S) :
    map f.toRingHom ≫ ground (K := K) T = ground (K := K) S := by
  rw [← map_comp]
  apply congrArg map
  exact RingHom.ext fun k => f.commutes k

set_option maxRecDepth 4400 in
set_option maxHeartbeats 4500000 in
-- Intersect the two genuine principal étale neighborhoods at the same original lift.
/-- The two original comparisons on completions produce the actual nodal étale chart with both
point equations and the original ground square. -/
theorem actualRationalCompletion_nodeNeighbourhood [IsNoetherianRing R] [Algebra.FiniteType K S]
    (ha : Function.Bijective (completionAt ρ a)) (hb : Function.Bijective (completionAt ρ b))
    (ho : ρ.comp b = nodeResidue K) :
    Nonempty (NodeNeighbourhood (ground (K := K) R)
      (map (ρ.comp a).toRingHom (IsLocalRing.closedPoint K))) := by
  obtain ⟨t, ht, htEtale⟩ := actualRationalCompletion_exists_etaleAway a ρ ha
  obtain ⟨u, hu, huEtale⟩ := actualRationalCompletion_exists_etaleAway b ρ hb
  let it := map (algebraMap S (Localization.Away t))
  let iu := map (algebraMap S (Localization.Away u))
  let leftChart := map a.toRingHom
  let rightChart := map b.toRingHom
  let p := map ρ.toRingHom
  let _ : IsOpenImmersion it :=
    Scheme.isOpenImmersion_SpecMap_localizationAway (R := CommRingCat.of S) t
  let _ : IsOpenImmersion iu :=
    Scheme.isOpenImmersion_SpecMap_localizationAway (R := CommRingCat.of S) u
  let θt : Localization.Away t →+* K :=
    IsLocalization.Away.lift t (g := ρ.toRingHom) (isUnit_iff_ne_zero.mpr ht)
  let θu : Localization.Away u →+* K :=
    IsLocalization.Away.lift u (g := ρ.toRingHom) (isUnit_iff_ne_zero.mpr hu)
  have htPoint : map θt ≫ it = p := by
    rw [← map_comp]
    apply congrArg map
    exact IsLocalization.Away.lift_comp t (g := ρ.toRingHom) (isUnit_iff_ne_zero.mpr ht)
  have huPoint : map θu ≫ iu = p := by
    rw [← map_comp]
    apply congrArg map
    exact IsLocalization.Away.lift_comp u (g := ρ.toRingHom) (isUnit_iff_ne_zero.mpr hu)
  let _ : Etale (it ≫ leftChart) := by
    rw [← map_comp]
    exact (HasRingHomProperty.Spec_iff (P := @Etale)).mpr htEtale
  let _ : Etale (iu ≫ rightChart) := by
    rw [← map_comp]
    exact (HasRingHomProperty.Spec_iff (P := @Etale)).mpr huEtale
  let pt := pullback.lift (map θt) (map θu) (htPoint.trans huPoint.symm)
  let c := pullback.fst it iu ≫ it ≫ leftChart
  let n := pullback.snd it iu ≫ iu ≫ rightChart
  refine ⟨{
    U := pullback it iu
    toCurve := c
    toNode := n
    curveEtale := inferInstanceAs (Etale (pullback.fst it iu ≫ (it ≫ leftChart)))
    nodeEtale := inferInstanceAs (Etale (pullback.snd it iu ≫ (iu ≫ rightChart)))
    point := pt (IsLocalRing.closedPoint K)
    curve_point := ?_
    origin_point := ?_
    ground_square := ?_ }⟩
  · rw [← Scheme.Hom.comp_apply]
    change (pt ≫ pullback.fst it iu ≫ it ≫ leftChart) (IsLocalRing.closedPoint K) = _
    rw [pullback.lift_fst_assoc, ← Category.assoc, htPoint]
    exact congrArg (fun f : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R) =>
      f (IsLocalRing.closedPoint K)) (map_comp a.toRingHom ρ.toRingHom).symm
  · rw [← Scheme.Hom.comp_apply]
    change (pt ≫ pullback.snd it iu ≫ iu ≫ rightChart) (IsLocalRing.closedPoint K) = _
    rw [pullback.lift_snd_assoc, ← Category.assoc, huPoint, ← map_comp]
    change map (ρ.comp b).toRingHom (IsLocalRing.closedPoint K) = _
    rw [ho]
    exact MarkedCurves.nodeOriginSection_closedPoint K
  · change (pullback.fst it iu ≫ it ≫ leftChart) ≫ ground (K := K) R =
      (pullback.snd it iu ≫ iu ≫ rightChart) ≫ ground (K := K) (CoordinateRing K)
    simp only [Category.assoc, leftChart, rightChart, map_over_ground]
    rw [← Category.assoc, ← Category.assoc, pullback.condition]

end WP.AlgebraicGeometry
