import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginOpenOrdinaryRedOccurrence
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinContactClassification

/-! Different actual ordinary edges have disjoint open images in the
original quotient, because their two-site pairs recover the true seam. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

open Set Metric
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.EuclideanConvexFan

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation

private def atlasVertexDepth (c : Code) (v : Vertex c) : ℕ :=
  match v.val with
  | none => 0
  | some p => p.length+1

private theorem adjacent_atlas_depth {c : Code} {v w : Vertex c} {j k : Fin 3}
    (h : AdjacentSides c v j w k) : atlasVertexDepth c w = atlasVertexDepth c v+1 := by
  obtain ⟨_,p,hv,h | ⟨q,b,rfl,hq,_⟩⟩ := h
  · rw [atlasVertexDepth,atlasVertexDepth,hv,h.2.1,h.1]
    rfl
  · rw [atlasVertexDepth,atlasVertexDepth,hv,hq]
    simp

private theorem actual_translated_atlas_corner (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (v : Vertex (.inl t.val)) (g d : R.cusps.lift.group) (j : Fin 3) :
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (g:SL(2,ℝ)))
      (finiteOriginKleinTileCorner t R (v,d) j) =
    finiteOriginKleinTileCorner t R (v,g*d) j := by
  have hB : triangleKleinCorner j ∈ closedBall (0:ℂ) 1 := by
    simpa only [mem_closedBall,dist_zero_right] using (triangleKleinCorner_norm j).le
  change kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (g:SL(2,ℝ)))
    (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ
      ((d:SL(2,ℝ))*finiteOriginKleinChart t R v)) (triangleKleinCorner j)) = _
  rw [←slKleinAction_mul_closed _ _ hB]
  change kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ
      ((g:SL(2,ℝ))*((d:SL(2,ℝ))*finiteOriginKleinChart t R v))) (triangleKleinCorner j) =
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ
      (((g*d:R.cusps.lift.group):SL(2,ℝ))*finiteOriginKleinChart t R v)) (triangleKleinCorner j)
  rw [Subgroup.coe_mul,mul_assoc]

private theorem finiteOriginKleinAtlasTile_contains_side_segment (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (a : Vertex (.inl t.val) × R.cusps.lift.group) (j : Fin 3)
    (q : ℂ) (hq : q ∈ ball (0:ℂ) 1)
    (hSide : q ∈ segment ℝ (finiteOriginKleinTileCorner t R a j)
      (finiteOriginKleinTileCorner t R a (j+1))) : q ∈ finiteOriginKleinAtlasTile t R a := by
  rw [finiteOriginKleinAtlasTile_eq_three_corners t R a j]
  refine ⟨hq,(convex_convexHull ℝ _).segment_subset ?_ ?_ hSide⟩
  · exact subset_convexHull ℝ _ (by simp)
  · exact subset_convexHull ℝ _ (by simp)

/-- Distinct physical ordinary edges cannot share a finite open point
on the original quotient. The open point determines its unique unordered
pair of nearest sites and hence its unique ordinary atlas seam. -/
theorem actual_finite_open_ordinary_edges_same_quotient_identify (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves)
    (v w v' w' : Vertex (.inl t.val)) (j k j' k' : Fin 3)
    (hS : AdjacentSides (.inl t.val) v j w k)
    (hS' : AdjacentSides (.inl t.val) v' j' w' k')
    (d d' : R.cusps.lift.group) (x y : ℍ) :
    let Δ := R.cusps.lift.group
    let p := finiteOriginKleinDualCenter t R (v,d)
    let q := finiteOriginKleinDualCenter t R (w,d)
    let p' := finiteOriginKleinDualCenter t R (v',d')
    let q' := finiteOriginKleinDualCenter t R (w',d')
    klein x ∈ segment ℝ p q → klein x ≠ p → klein x ≠ q →
    klein y ∈ segment ℝ p' q' → klein y ≠ p' → klein y ≠ q' →
    WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ x =
      WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ y →
    v = v' ∧ w = w' := by
  intro Δ p q p' q' hx hx₀ hx₁ hy hy₀ hy₁ heq
  let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
  let C := R.cusps.atlas.scaling (R.cusps.labels i)
  let M (e : Δ) := C⁻¹*((e⁻¹:Δ):SL(2,ℝ))
  let pole (e : Δ) := originKleinPole (M e)
  obtain ⟨a,b,ha,hb,hNe,he⟩ := actual_finite_open_ordinary_dual_edge_exactly_two_sites t R hN v w j k hS d
  obtain ⟨a',b',ha',hb',hNe',he'⟩ :=
    actual_finite_open_ordinary_dual_edge_exactly_two_sites t R hN v' w' j' k' hS' d'
  obtain ⟨hMax,hTwo⟩ := he x hx hx₀ hx₁
  obtain ⟨hMax',hTwo'⟩ := he' y hy hy₀ hy₁
  obtain ⟨g,hg⟩ := (WP.Geometry.HyperbolicModel.OrbitSurface.projection_eq_iff Δ x y).mp heq
  have hG : (g:SL(2,ℝ)) • x = y := hg
  let A := (v,g*d)
  let B := (w,g*d)
  let E := (v',d')
  let F := (w',d')
  let U (c : Vertex (.inl t.val) × Δ) := finiteOriginKleinTileCorner t R c
  have hM (e : Δ) : M (g*e) = M e*(g:SL(2,ℝ))⁻¹ := by
    simp only [M,Subgroup.coe_inv,Subgroup.coe_mul,mul_inv_rev,mul_assoc]
  have hHeight (e : Δ) : (M (g*e) • y).im = (M e • x).im := by
    rw [←hG,hM,mul_smul,inv_smul_smul]
  have hPole (e : Δ) : pole (g*e) =
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (g:SL(2,ℝ))) (pole e) := by
    change originKleinPole (M (g*e)) = _
    rw [hM,originKleinPole_precompose]
  have hMap (e : Δ) (heq : (M e • x).im = (M a • x).im) : pole (g*e) = pole a' ∨ pole (g*e) = pole b' := by
    apply (hTwo' (g*e)).mp
    apply le_antisymm (hMax' (g*e))
    have H := hHeight (g⁻¹*a')
    rw [show g*(g⁻¹*a') = a' by group] at H
    rw [H,hHeight,heq]
    exact hMax (g⁻¹*a')
  have ha₀ : pole (g*a) = U A j := by
    change pole a = U (v,d) j at ha
    rw [hPole,ha]
    exact actual_translated_atlas_corner t R v g d j
  have hb₀ : pole (g*b) = U A (j+1) := by
    change pole b = U (v,d) (j+1) at hb
    rw [hPole,hb]
    exact actual_translated_atlas_corner t R v g d (j+1)
  have ha₁ : pole a' = U E j' := ha'
  have hb₁ : pole b' = U E (j'+1) := hb'
  have hDistinct : pole (g*a) ≠ pole (g*b) := by
    let T := Matrix.SpecialLinearGroup.mapGL ℝ (g:SL(2,ℝ))
    have hqa : pole a ∈ closedBall (0:ℂ) 1 := by
      simpa only [mem_closedBall,dist_zero_right] using (originKleinPole_norm (M a)).le
    have hqb : pole b ∈ closedBall (0:ℂ) 1 := by
      simpa only [mem_closedBall,dist_zero_right] using (originKleinPole_norm (M b)).le
    rw [hPole,hPole]
    exact fun hh => hNe (kleinAction_injOn_closedDisk T hqa hqb hh)
  have hF : (U A j = U E j' ∧ U A (j+1) = U E (j'+1)) ∨
      (U A j = U E (j'+1) ∧ U A (j+1) = U E j') := by
    have H := hMap a rfl
    have K := hMap b ((hTwo b).mpr (.inr rfl))
    rw [ha₀,ha₁,hb₁] at H
    rw [hb₀,ha₁,hb₁] at K
    rw [ha₀,hb₀] at hDistinct
    rcases H with H | H <;> rcases K with K | K
    · exact (hDistinct (H.trans K.symm)).elim
    · exact .inl ⟨H,K⟩
    · exact .inr ⟨H,K⟩
    · exact (hDistinct (H.trans K.symm)).elim
  let r := (1/2:ℝ) • U E j'+(1/2:ℝ) • U E (j'+1)
  have hNe'' : U E j' ≠ U E (j'+1) := by rwa [←ha₁,←hb₁]
  have hB : r ∈ ball (0:ℂ) 1 := klein_ideal_midpoint_mem_ball
    (finiteOriginKleinTileCorner_norm t R E j') (finiteOriginKleinTileCorner_norm t R E (j'+1)) hNe''
  have hOn : r ∈ segment ℝ (U E j') (U E (j'+1)) := ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,rfl⟩
  have hOn' : r ∈ segment ℝ (U A j) (U A (j+1)) := by
    rcases hF with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
    · rwa [h₀,h₁]
    · rwa [h₀,h₁,segment_symm]
  have hSeam := actual_finite_klein_seam_corners R.geometry.atlas v w j k hS
    (finiteOriginKleinChart t R v) (finiteOriginKleinChart t R w) ((g*d:Δ):SL(2,ℝ))
    (finiteOriginKleinChart_mk t R v) (finiteOriginKleinChart_mk t R w)
  have hSeam' := actual_finite_klein_seam_corners R.geometry.atlas v' w' j' k' hS'
    (finiteOriginKleinChart t R v') (finiteOriginKleinChart t R w') (d':SL(2,ℝ))
    (finiteOriginKleinChart_mk t R v') (finiteOriginKleinChart_mk t R w')
  have hA₀ : U A j = U B (k+1) := hSeam.1
  have hA₁ : U A (j+1) = U B k := hSeam.2.1
  have hE₀ : U E j' = U F (k'+1) := hSeam'.1
  have hE₁ : U E (j'+1) = U F k' := hSeam'.2.1
  have hA : r ∈ finiteOriginKleinAtlasTile t R A :=
    finiteOriginKleinAtlasTile_contains_side_segment t R A j r hB hOn'
  have hC : r ∈ finiteOriginKleinAtlasTile t R B := by
    apply finiteOriginKleinAtlasTile_contains_side_segment t R B k r hB
    change r ∈ segment ℝ (U B k) (U B (k+1))
    rwa [←hA₀,←hA₁,segment_symm]
  have hE : r ∈ finiteOriginKleinAtlasTile t R E :=
    finiteOriginKleinAtlasTile_contains_side_segment t R E j' r hB hOn
  have hR : orient (U E j') (U E (j'+1)) r = 0 := by
    dsimp only [r]
    simp only [orient,cross,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
      Complex.smul_re,Complex.smul_im,smul_eq_mul]
    ring
  have hXA := finiteOriginKleinAtlasTiles_only_side_pair t R E F A j' k' hE₀ hE₁ r hE hR hA
  have hXB := finiteOriginKleinAtlasTiles_only_side_pair t R E F B j' k' hE₀ hE₁ r hE hR hC
  have hV := adjacent_atlas_depth hS
  have hV' := adjacent_atlas_depth hS'
  rcases hXA with H | H <;> rcases hXB with K | K
  · have h := congrArg Prod.fst (H.trans K.symm)
    change v = w at h
    rw [h] at hV
    omega
  · exact ⟨congrArg Prod.fst H,congrArg Prod.fst K⟩
  · have h : v = w' := congrArg Prod.fst H
    have h' : w = v' := congrArg Prod.fst K
    rw [h,h'] at hV
    omega
  · have h := congrArg Prod.fst (H.trans K.symm)
    change v = w at h
    rw [h] at hV
    omega

end WP.V5.Brownian.BC
