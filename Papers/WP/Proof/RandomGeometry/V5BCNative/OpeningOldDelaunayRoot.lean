import Papers.WP.Proof.RandomGeometry.V5BCNative.OpeningOriginLiftOrbit
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OldWPLeafFrame

/-! The literal finite root Voronoi problem of the old decorated surface
and its consequence for the two physical normalized opening ribs. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

open Set MeasureTheory Filter
open scoped UpperHalfPlane ENNReal MatrixGroups
universe u v w

namespace WP.V5.Brownian.BC.OpeningHead

open WP.V5.Local WP.V5.Local.Representation WP.V5.Brownian.BC.Geometry Common
open WP.V5.CuspOpening

/-- The endpoint where the three physical origin levels in the root block
meet and whose outgoing vertical branch has the two root lifts nearest.
The comparison is with the entire old origin orbit of the same developed
surface. -/
def oldOpeningRootVoronoiCorner (t : StrictFiniteTree 0) (R : FiniteRealization t.val) : Set ℍ :=
  letI := R.verticesFinite
  letI := Fintype.ofFinite (Vertex (.inl t.val))
  let Γ := actualGroup R.geometry.atlas R.geometry.holonomy
  let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
  let a₀ : PSL2 := QuotientGroup.mk (R.cusps.atlas.scaling (R.cusps.labels i))
  let S := finiteOriginScale t.val
  let V := oldOpeningAdjacentVertex t.val
  let H := (horocycleData (fun j => S * vertexLambdas (.inl t.val) V j)).2.2
  let D := Real.sqrt 2 / S
  let A (z : ℍ) := (z.re^2+z.im^2)/(D*z.im)
  let B (z : ℍ) := ((z.re-1)^2+z.im^2)/(D*z.im)
  let C (z : ℍ) := H / (((R.geometry.atlas.chart V)⁻¹) • z).im
  {v | A v = B v ∧ A v = C v ∧ ∀ z : ℍ, z.re = v.re → v.im ≤ z.im →
    ∀ γ : Deck Γ, A z ≤ 1 / ((a₀⁻¹*(γ:PSL2)⁻¹) • z).im}

/-- The ordinary decorated Delaunay–Voronoi identification for the old BC
root edge and its adjacent triangle. Budd–Curien Sections 3.2 and 7.1
and Proposition 4 describe this root block with the same old single-origin
decoration. The required output concerns its physical Voronoi geometry. -/
def ClassicalBCOldRootDelaunay : Prop :=
  ∀ (t : StrictFiniteTree 0) (R : FiniteRealization t.val),
    2 ≤ t.val.1.numLeaves → (oldOpeningRootVoronoiCorner t R).Nonempty

private theorem old_opening_strict_root_angle_domain (t : StrictFiniteTree 0)
    (hN : 2 ≤ t.val.1.numLeaves) :
    0 < (openingHeadAngles t.val).1 ∧ 0 < (openingHeadAngles t.val).2 ∧
      (openingHeadAngles t.val).1+(openingHeadAngles t.val).2 < Real.pi := by
  obtain ⟨⟨s,x⟩,ht⟩ := t
  cases s with
  | nil => contradiction
  | node u l r =>
    cases u
    exact ⟨ht.2.2.1,ht.2.2.2.1,ht.2.2.2.2.2.1⟩


/-- The actual locus of points jointly closest to the two root origin
lifts. The other possible lifts run through the full old deck group. -/
def oldOpeningRootVoronoiStem (t : StrictFiniteTree 0) (R : FiniteRealization t.val) : Set ℍ :=
  letI := R.verticesFinite
  letI := Fintype.ofFinite (Vertex (.inl t.val))
  let Γ := actualGroup R.geometry.atlas R.geometry.holonomy
  let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
  let a₀ : PSL2 := QuotientGroup.mk (R.cusps.atlas.scaling (R.cusps.labels i))
  let D := Real.sqrt 2 / finiteOriginScale t.val
  {z | z.re = 1/2 ∧ ∀ γ : Deck Γ,
    (z.re^2+z.im^2)/(D*z.im) ≤ 1 / ((a₀⁻¹*(γ:PSL2)⁻¹) • z).im}

/-- The genuine nearest-lift root branch is exactly the vertical ray
starting at the certified corner. Below it the third actual origin
translate is strictly nearer. -/
theorem old_opening_root_voronoi_stem_eq_ray (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves) {v : ℍ}
    (hv : v ∈ oldOpeningRootVoronoiCorner t R) :
    oldOpeningRootVoronoiStem t R = {z : ℍ | z.re = v.re ∧ v.im ≤ z.im} := by
  let := R.verticesFinite
  let := Fintype.ofFinite (Vertex (.inl t.val))
  let Γ := actualGroup R.geometry.atlas R.geometry.holonomy
  let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
  let a₀ : PSL2 := QuotientGroup.mk (R.cusps.atlas.scaling (R.cusps.labels i))
  let S := finiteOriginScale t.val
  let D := Real.sqrt 2 / S
  let V := oldOpeningAdjacentVertex t.val
  let H := (horocycleData (fun j => S * vertexLambdas (.inl t.val) V j)).2.2
  let a := (openingHeadAngles t.val).1
  let b := (openingHeadAngles t.val).2
  let u := Real.sin a
  let w := Real.sin b
  let s := Real.sin (a+b)
  let r := u/(u+w)
  let d := (s/(u+w))^2
  obtain ⟨ha,hb,hab⟩ := old_opening_strict_root_angle_domain t hN
  have hu : 0 < u := Real.sin_pos_of_pos_of_lt_pi ha (by linarith)
  have hw : 0 < w := Real.sin_pos_of_pos_of_lt_pi hb (by linarith)
  have hs : 0 < s := Real.sin_pos_of_pos_of_lt_pi (add_pos ha hb) hab
  have hd : 0 < d := sq_pos_of_pos (div_pos hs (add_pos hu hw))
  have hS : 0 < S := WP.V5.Brownian.BC.OriginLevelDictionary.actual_finiteOriginScale_positive t
  have hD : 0 < D := by dsimp [D]; positivity
  have he := (old_opening_actual_three_origin_ratios t R hN v).mp ⟨hv.1,hv.2.1⟩
  obtain ⟨_,hd₁,hEq⟩ := old_opening_local_three_circle_height a b ha hb hab
  have hAt : d*(v.im^2+(1/2:ℝ)^2) = v.im^2+(1/2-r)^2 := (hEq _ v.im_pos).mpr he.2
  obtain ⟨γ,hγ⟩ := old_opening_adjacent_origin_level_mem_deck_orbit t R hN
  ext z
  change (z.re=1/2 ∧ ∀ γ : Deck Γ,
      (z.re^2+z.im^2)/(D*z.im) ≤ 1/((a₀⁻¹*(γ:PSL2)⁻¹) • z).im) ↔ z.re=v.re ∧ v.im≤z.im
  constructor
  · rintro ⟨hz,hLower⟩
    refine ⟨hz.trans he.1.symm,?_⟩
    have hC : H / (((R.geometry.atlas.chart V)⁻¹) • z).im = ((z.re-r)^2+z.im^2)/(D*d*z.im) :=
      old_opening_actual_adjacent_origin_horocycle t.val R hN S hS hu hw hs z
    have hLev := hLower γ
    have hγz : H / (((R.geometry.atlas.chart V)⁻¹) • z).im = 1 / ((a₀⁻¹*(γ:PSL2)⁻¹) • z).im := hγ z
    rw [←hγz,hC,hz] at hLev
    have hDen := mul_pos hD z.im_pos
    have hDen' := mul_pos (mul_pos hD hd) z.im_pos
    have hI := (div_le_div_iff₀ hDen hDen').mp hLev
    rw [show D*d*z.im=d*(D*z.im) by ring,←mul_assoc] at hI
    have hI' := (mul_le_mul_iff_left₀ hDen).mp hI
    have hDiff : 0 ≤ (1-d)*(z.im^2-v.im^2) := by nlinarith only [hI',hAt]
    by_contra! hSmall
    have hSq : z.im^2 < v.im^2 := (sq_lt_sq₀ z.im_pos.le v.im_pos.le).mpr hSmall
    exact not_lt_of_ge hDiff (mul_neg_of_pos_of_neg (sub_pos.mpr hd₁) (sub_neg.mpr hSq))
  · rintro ⟨hz,hAbove⟩
    exact ⟨hz.trans he.1,hv.2.2 z hz hAbove⟩

/-- At the true old Voronoi corner the two lower physical ribs have
precisely the maximum used by the original coordinate height tail. -/
theorem old_opening_true_voronoi_corner_rib_height (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves) {v : ℍ}
    (hv : v ∈ oldOpeningRootVoronoiCorner t R) :
    IsGreatest (UpperHalfPlane.im '' (oldOpeningLeftRibAt v ∪ oldOpeningRightRibAt v))
      (normalizedOpeningTileHeight (openingHeadAngles t.val)) := by
  have he := (old_opening_actual_three_origin_ratios t R hN v).mp ⟨hv.1,hv.2.1⟩
  obtain ⟨ha,hb,hab⟩ := old_opening_strict_root_angle_domain t hN
  have hPos : 0 ≤ (openingHeadAngles t.val).1 ∧ 0 ≤ (openingHeadAngles t.val).2 ∧
      0 < (openingHeadAngles t.val).1+(openingHeadAngles t.val).2 ∧
      (openingHeadAngles t.val).1+(openingHeadAngles t.val).2 < Real.pi :=
    ⟨ha.le,hb.le,add_pos ha hb,hab⟩
  have hn := old_opening_rib_height_isGreatest v he.1
  rw [he.2] at hn
  simpa only [normalizedOpeningTileHeight,ite_eq_left hPos] using hn

open WP.V5.Local.Joint WP.V5.Local.WPSource WP.External.HyperbolicPacking

variable {P : WP.PsiTheory} {G : WP.External.WeilPeterssonGeometry.{u,v} P}
  {H : WP.External.HyperbolicCurveGeometry.{u,v,w} G}
  {A : AmbientRealization H} {hc : CompleteAmbient A}

/-- The actual nondegenerate old root tile, on the same original WP
sample and decoded surface, has the original normalized height almost
surely. The only new explicit premise is the ordinary finite Delaunay
root identification. -/
theorem original_wp_true_voronoi_rib_height_ae
    (hBC : ClassicalBCOldRootDelaunay)
    {N : ℕ} (hN : 2 ≤ N) {B : SourceBundle A hc}
    {hs : WP.Stable 0 (N+2)} {W : ClassicalWPTypeSource B 0 (N+2) hs}
    {F : ClassicalFiniteGeometrySource} (D : ClassicalFiniteWPDictionary B N hs W F) :
    ∀ᵐ X ∂WP.External.wpProbability G 0 (N+2),
      ∃ ht : StrictAdmissible 0 (D.encode X).1.1 (D.encode X).1.2,
        let t : StrictFiniteTree 0 := ⟨(D.encode X).1,ht⟩
        let R := F.realize t
        ∃ v ∈ oldOpeningRootVoronoiCorner t R,
          IsGreatest (UpperHalfPlane.im '' (oldOpeningLeftRibAt v ∪ oldOpeningRightRibAt v))
            (originalWPNormalizedTileHeight D X) := by
  change ∀ᵐ X ∂((G.wpMeasure 0 (N+2) (fun _ => 0) univ)⁻¹ •
    G.wpMeasure 0 (N+2) (fun _ => 0)), _
  apply Measure.ae_smul_measure
  filter_upwards [D.geometry_ae] with X hX
  obtain ⟨ht,hLeaves,_⟩ := hX
  let t : StrictFiniteTree 0 := ⟨(D.encode X).1,ht⟩
  let R := F.realize t
  have hRoot : 2 ≤ t.val.1.numLeaves := by simpa only [t,hLeaves] using hN
  obtain ⟨v,hv⟩ := hBC t R hRoot
  exact ⟨ht,v,hv,old_opening_true_voronoi_corner_rib_height t R hRoot hv⟩


/-- Under the ordinary finite decorated Delaunay identification, the
original old WP height bound applies to the maximum of the two physical
target-leaf ribs in the same normalized frame. The degenerate three-cusp
cell uses its actual fixed height. -/
theorem original_wp_actual_root_rib_height_tail (hBC : ClassicalBCOldRootDelaunay) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 1 ≤ N → ∀ (B : SourceBundle A hc)
      (hs : WP.Stable 0 (N+2)) (W : ClassicalWPTypeSource B 0 (N+2) hs)
      (F : ClassicalFiniteGeometrySource) (D : ClassicalFiniteWPDictionary B N hs W F),
      ∃ H_Q : G.Moduli 0 (N+2) (fun _ => 0) → ℝ, Measurable H_Q ∧
        (∀ H : ℝ, 2 ≤ H →
          WP.External.wpProbability G 0 (N+2) {X | H < H_Q X} ≤ ENNReal.ofReal (C/H^2)) ∧
        (∀ᵐ X ∂WP.External.wpProbability G 0 (N+2),
          ∃ ht : StrictAdmissible 0 (D.encode X).1.1 (D.encode X).1.2,
            let t : StrictFiniteTree 0 := ⟨(D.encode X).1,ht⟩
            let R := F.realize t
            ∃ C : PSL2,
              (Deck (B.group 0 (N+2) hs X)).map (MulAut.conj C).toMonoidHom =
                holonomyGroup R.geometry.atlas ∧
              C * (((W.sourceCusps X).peripheral.generator 0) : PSL2) * C⁻¹ =
                (QuotientGroup.mk (openingMatrix 0) : PSL2) ∧
              ∃ S : Set ℍ,
                (if N = 1 then S = oldOpeningTriplyPuncturedRibs t.val R else
                  ∃ v ∈ oldOpeningRootVoronoiCorner t R,
                    oldOpeningRootVoronoiStem t R = {z : ℍ | z.re=v.re ∧ v.im≤z.im} ∧
                    S = oldOpeningLeftRibAt v ∪ oldOpeningRightRibAt v) ∧
                IsGreatest (UpperHalfPlane.im '' S) (H_Q X)) := by
  obtain ⟨C,hC,hTail⟩ := original_wp_normalized_tile_height_tail_all (A:=A) (hcomplete:=hc)
  refine ⟨C,hC,?_⟩
  intro N hN B hs W F D
  have hSizes : ∀ᵐ X ∂WP.External.wpProbability G 0 (N+2), (D.encode X).1.1.numLeaves = N := by
    change ∀ᵐ X ∂((G.wpMeasure 0 (N+2) (fun _ => 0) univ)⁻¹ •
      G.wpMeasure 0 (N+2) (fun _ => 0)), _
    apply Measure.ae_smul_measure
    filter_upwards [D.geometry_ae] with X hX
    obtain ⟨_,he,_⟩ := hX
    exact he
  by_cases hOne : N = 1
  · refine ⟨fun _ => 1/4,measurable_const,?_,?_⟩
    · intro H hH
      have he : {X : G.Moduli 0 (N+2) (fun _ => 0) | H < (1/4:ℝ)} = ∅ := by
        ext X
        constructor
        · intro h
          change H < (1/4:ℝ) at h
          exact False.elim (by linarith : False)
        · exact False.elim
      rw [he,measure_empty]
      exact bot_le
    · filter_upwards [WP.V5.CuspOpening.old_wp_opening_leaf_period_one_ae D,hSizes] with X hNorm hSize
      obtain ⟨ht,a,hGroup,hAct⟩ := hNorm
      let t : StrictFiniteTree 0 := ⟨(D.encode X).1,ht⟩
      let R := F.realize t
      refine ⟨ht,a,hGroup,hAct,oldOpeningTriplyPuncturedRibs t.val R,?_,
        old_opening_triply_punctured_rib_height t.val R (hSize.trans hOne)⟩
      rw [ite_eq_left hOne]
  · have hN' : 2 ≤ N := by omega
    refine ⟨originalWPNormalizedTileHeight D,originalWPNormalizedTileHeight_measurable D,
      hTail N hN B hs W F D,?_⟩
    filter_upwards [WP.V5.CuspOpening.old_wp_opening_leaf_period_one_ae D,
      original_wp_true_voronoi_rib_height_ae hBC hN' D,hSizes] with X hNorm hRib hSize
    obtain ⟨ht,a,hGroup,hAct⟩ := hNorm
    obtain ⟨ht',v,hv,hMax⟩ := hRib
    refine ⟨ht,a,hGroup,hAct,oldOpeningLeftRibAt v ∪ oldOpeningRightRibAt v,?_,hMax⟩
    rw [ite_eq_right hOne]
    exact ⟨v,hv,old_opening_root_voronoi_stem_eq_ray _ _ (hSize.symm ▸ hN') hv,rfl⟩

end WP.V5.Brownian.BC.OpeningHead
