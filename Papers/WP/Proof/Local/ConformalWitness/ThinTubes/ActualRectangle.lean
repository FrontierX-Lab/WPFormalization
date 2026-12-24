import Papers.WP.Proof.Local.ConformalWitness.ThinTubes.KleinRectangle

/-! The actual injective rectangle in the SAME original quotient, with exact
network, point and signed-side graphs and genuinely connected two sides. -/

noncomputable section
open Set Topology Metric
open scoped UpperHalfPlane

namespace WP.V5.Local.ConformalWitness.ThinTubes

open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.ConformalWitness.BasedLoops WP.V5.Local.ConformalWitness.ChordGerms
open WP.Geometry.HyperbolicGaussBonnet

abbrev rectangle (s t eps : ℝ) : Set (ℝ × ℝ) := Ioo s t ×ˢ Ioo (-eps) eps

/-- The original inverse Klein map, on the actual rectangle proved inside its
unit disk. No quotient map or topology is redefined. -/
def liftRectangle (v : ℂ) (hv : v ≠ 0) (s t eps : ℝ)
    (hB : ∀ p ∈ rectangle s t eps, planeCoordinates v hv p ∈ ball (0 : ℂ) 1) :
    rectangle s t eps → ℍ :=
  fun p => kleinHomeomorph.symm ⟨planeCoordinates v hv p.val, hB p.val p.property⟩

theorem liftRectangle_klein (v : ℂ) (hv : v ≠ 0) (s t eps : ℝ)
    (hB : ∀ p ∈ rectangle s t eps, planeCoordinates v hv p ∈ ball (0 : ℂ) 1)
    (p : rectangle s t eps) :
    klein (liftRectangle v hv s t eps hB p) = planeCoordinates v hv p.val :=
  congrArg Subtype.val (kleinHomeomorph.apply_symm_apply _)

theorem liftRectangle_isOpenEmbedding (v : ℂ) (hv : v ≠ 0) (s t eps : ℝ)
    (hB : ∀ p ∈ rectangle s t eps, planeCoordinates v hv p ∈ ball (0 : ℂ) 1) :
    IsOpenEmbedding (liftRectangle v hv s t eps hB) := by
  let f : rectangle s t eps → ℂ := fun p => planeCoordinates v hv p.val
  have hc : Continuous f := (planeCoordinates v hv).continuous.comp continuous_subtype_val
  have ho : IsOpenMap f := (planeCoordinates v hv).isOpenMap.comp
    (isOpen_Ioo.prod isOpen_Ioo).isOpenEmbedding_subtypeVal.isOpenMap
  have hbc (p : rectangle s t eps) : f p ∈ ball (0 : ℂ) 1 := hB p.val p.property
  have hL : Continuous (liftRectangle v hv s t eps hB) :=
    kleinHomeomorph.symm.continuous.comp (hc.codRestrict hbc)
  have hLo : IsOpenMap (liftRectangle v hv s t eps hB) :=
    kleinHomeomorph.symm.isOpenMap.comp (ho.codRestrict hbc)
  have hLi : Function.Injective (liftRectangle v hv s t eps hB) := by
    intro p q he
    apply Subtype.val_injective
    apply (planeCoordinates v hv).injective
    exact (liftRectangle_klein v hv s t eps hB p).symm.trans
      ((congrArg klein he).trans (liftRectangle_klein v hv s t eps hB q))
  exact IsOpenEmbedding.of_continuous_injective_isOpenMap hL hLi hLo

/-- The same actual central arc has a genuine two-sided open rectangle in the
original quotient. All points, the entire network and both signed sides are
retained, not just the dimension or an abstract graph model. -/
theorem exists_actual_edge_rectangle (Gamma : SurfaceGroup) (a : Fin 2 → PSL2)
    (hf : ∀ i, parameterFibers Gamma selfAllowed (a i) (a i))
    (hcross : parameterFibers Gamma crossAllowed (a 0) (a 1))
    (i : Fin 2) (s t : unitInterval) (hs : 0 < s) (hst : s < t) (ht : t < 1)
    (U : Set (OrbitSurface Gamma)) (hU : IsOpen U)
    (hNU : (⋃ j : Fin 2, range (projectedSegment Gamma (a j))) ⊆ U) :
    ∃ hv : radialVector (a i) ≠ 0, ∃ eps : ℝ, 0 < eps ∧
      ∃ hB : ∀ p ∈ rectangle s t eps,
        planeCoordinates (radialVector (a i)) hv p ∈ ball (0 : ℂ) 1,
      let L := liftRectangle (radialVector (a i)) hv s t eps hB
      let F := projection Gamma ∘ L
      IsOpenEmbedding F ∧ range F ⊆ U ∧
        (∀ p, klein (L p) = planeCoordinates (radialVector (a i)) hv p.val) ∧
        (∀ p, F p ∈ (⋃ j : Fin 2, range (projectedSegment Gamma (a j))) ↔ p.val.2 = 0) ∧
        IsPathConnected (F '' {p | 0 < p.val.2}) ∧
        IsPathConnected (F '' {p | p.val.2 < 0}) ∧
        (∀ p, (0 < complexCross (radialVector (a i)) (klein (L p)) ↔ 0 < p.val.2) ∧
          (complexCross (radialVector (a i)) (klein (L p)) < 0 ↔ p.val.2 < 0)) := by
  have hv : radialVector (a i) ≠ 0 := by
    intro he
    apply ShortNetwork.selfFibers_mover Gamma (hf i)
    apply klein_injective
    exact klein_root.trans he.symm
  obtain ⟨W, hW, hKW, hWU, hWinj, hgraph⟩ :=
    exists_interior_tube Gamma a hf hcross i s t hs ht U hU hNU
  have hko : IsOpenMap klein :=
    isOpen_ball.isOpenEmbedding_subtypeVal.isOpenMap.comp kleinHomeomorph.isOpenMap
  have hG : IsOpen (klein '' W) := hko W hW
  have hKG : (fun x : ℝ => x • radialVector (a i)) '' Icc (s : ℝ) (t : ℝ) ⊆ klein '' W := by
    rintro z ⟨x, hx, rfl⟩
    let u : unitInterval := ⟨x, le_trans s.property.1 hx.1, le_trans hx.2 t.property.2⟩
    refine ⟨segment (a i) u, hKW ⟨u, hx, rfl⟩, ?_⟩
    exact klein_segment (a i) u
  obtain ⟨eps, heps, hrect⟩ := exists_uniform_rectangle
    (radialVector (a i)) hv s t (klein '' W) hG hKG
  have hbox (p : ℝ × ℝ) (hp : p ∈ rectangle s t eps) :
      planeCoordinates (radialVector (a i)) hv p ∈ klein '' W := by
    exact hrect p.1 ⟨hp.1.1.le, hp.1.2.le⟩ p.2 (abs_lt.mpr hp.2)
  have hB (p : ℝ × ℝ) (hp : p ∈ rectangle s t eps) :
      planeCoordinates (radialVector (a i)) hv p ∈ ball (0 : ℂ) 1 := by
    obtain ⟨z, _, hz⟩ := hbox p hp
    rw [← hz]
    simpa only [mem_ball, dist_zero_right] using klein_norm_lt_one z
  let L := liftRectangle (radialVector (a i)) hv s t eps hB
  let F := projection Gamma ∘ L
  have hLK (p : rectangle s t eps) : klein (L p) = planeCoordinates (radialVector (a i)) hv p.val :=
    liftRectangle_klein _ _ _ _ _ _ _
  have hLW (p : rectangle s t eps) : L p ∈ W := by
    obtain ⟨z, hzW, hz⟩ := hbox p.val p.property
    have he : z = L p := klein_injective (hz.trans (hLK p).symm)
    exact he ▸ hzW
  have hLo : IsOpenEmbedding L := liftRectangle_isOpenEmbedding _ _ _ _ _ _
  have hFc : Continuous F := (continuous_projection Gamma).comp hLo.continuous
  have hFi : Function.Injective F := by
    intro p q he
    exact hLo.injective (hWinj (hLW p) (hLW q) he)
  have hFo : IsOpenMap F :=
    (CompactTopology.projection_isLocalHomeomorph Gamma).isOpenMap.comp hLo.isOpenMap
  refine ⟨hv, eps, heps, hB, ?_⟩
  change IsOpenEmbedding F ∧ _
  refine ⟨IsOpenEmbedding.of_continuous_injective_isOpenMap hFc hFi hFo,
    ?_, hLK, ?_, ?_, ?_, ?_⟩
  · rintro z ⟨p, rfl⟩
    exact hWU (hLW p)
  · intro p
    change projection Gamma (L p) ∈ (⋃ j : Fin 2, range (projectedSegment Gamma (a j))) ↔ _
    rw [hgraph (L p) (hLW p)]
    constructor
    · rintro ⟨u, hu⟩
      have he : planeCoordinates (radialVector (a i)) hv p.val =
          planeCoordinates (radialVector (a i)) hv (u, 0) := by
        rw [← hLK p, ← hu, klein_segment, planeCoordinates_zero]
      exact congrArg Prod.snd ((planeCoordinates (radialVector (a i)) hv).injective he)
    · intro hp0
      let u : unitInterval := ⟨p.val.1,
        le_trans s.property.1 p.property.1.1.le, le_trans p.property.1.2.le t.property.2⟩
      refine ⟨u, klein_injective ?_⟩
      rw [klein_segment, hLK p]
      have hp : p.val = ((u : ℝ), 0) := Prod.ext rfl hp0
      rw [hp, planeCoordinates_zero]
  · have hp : IsPathConnected (Ioo (s : ℝ) t ×ˢ Ioo (0 : ℝ) eps) :=
      ((convex_Ioo (s : ℝ) t).prod (convex_Ioo (0 : ℝ) eps)).isPathConnected
        ((nonempty_Ioo.mpr (show (s : ℝ) < (t : ℝ) from hst)).prod (nonempty_Ioo.mpr heps))
    have hin : Ioo (s : ℝ) t ×ˢ Ioo (0 : ℝ) eps ⊆ rectangle s t eps :=
      fun _ hx => ⟨hx.1, lt_trans (neg_neg_of_pos heps) hx.2.1, hx.2.2⟩
    have heq : ((↑) : rectangle s t eps → ℝ × ℝ) ⁻¹'
        (Ioo (s : ℝ) t ×ˢ Ioo (0 : ℝ) eps) = {p | 0 < p.val.2} := by
      ext p
      exact ⟨fun h => h.2.1, fun h => ⟨p.property.1, h, p.property.2.2⟩⟩
    rw [← heq]
    exact (hp.preimage_coe hin).image hFc
  · have hp : IsPathConnected (Ioo (s : ℝ) t ×ˢ Ioo (-eps) (0 : ℝ)) :=
      ((convex_Ioo (s : ℝ) t).prod (convex_Ioo (-eps) (0 : ℝ))).isPathConnected
        ((nonempty_Ioo.mpr (show (s : ℝ) < (t : ℝ) from hst)).prod (nonempty_Ioo.mpr (neg_neg_of_pos heps)))
    have hin : Ioo (s : ℝ) t ×ˢ Ioo (-eps) (0 : ℝ) ⊆ rectangle s t eps :=
      fun _ hx => ⟨hx.1, hx.2.1, lt_trans hx.2.2 heps⟩
    have heq : ((↑) : rectangle s t eps → ℝ × ℝ) ⁻¹'
        (Ioo (s : ℝ) t ×ˢ Ioo (-eps) (0 : ℝ)) = {p | p.val.2 < 0} := by
      ext p
      exact ⟨fun h => h.2.2, fun h => ⟨p.property.1, p.property.2.1, h⟩⟩
    rw [← heq]
    exact (hp.preimage_coe hin).image hFc
  · intro p
    rw [hLK p]
    exact planeCoordinates_side _ _ _ _

end WP.V5.Local.ConformalWitness.ThinTubes
