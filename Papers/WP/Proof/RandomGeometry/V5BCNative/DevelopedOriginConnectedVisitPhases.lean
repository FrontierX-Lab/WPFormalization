import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginCornerCodeReadout
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginFoldedVisitPhases
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginOldRootFoldPhase
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginVisitEndpointCoordinate

/-! The Borel corner tags now read both physical visits of every original
edge, including the two occurrences next to the original folded root. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry CodeCoordinates
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource

/-- The old root, folded leaves and numbered cubic corners of an actual
finite tree use the same tags as its original directed visits. -/
def finiteOriginRedVertexCornerTag (t : StrictFiniteTree 0)
    (v : Vertex (.inl t.val)) (j : Fin 3) : Option (List Bool × Option (Fin 3)) :=
  v.val.map (fun p => (p,if (vertexAngles (.inl t.val) v).isSome then some j else none))

/-- The actual open period lift of one directed visit, with the
specified original marked pole and the exact phases of its endpoints. -/
def finiteOriginMarkedVisitPhaseWindow (t : StrictFiniteTree 0) (R : FiniteRealization t.val)
    (v w : Vertex (.inl t.val)) (p : ℂ) (a b : ℝ) : Prop :=
  ∃ (δ : R.cusps.lift.group) (l u : ℝ),
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ ((finiteOriginUnitFrame t R)⁻¹*(δ:SL(2,ℝ)))) p =
        Complex.I ∧
    l < u ∧ u ≤ l+1 ∧ Int.fract l = a ∧ Int.fract u = b ∧
    finiteOriginOpenVisitOccupied t R v w 1 δ l u

/-- The marked interval also retains the precise developed abscissas of
both actual finite or ideal dual vertices in its original orientation. -/
def finiteOriginDirectedPhaseWindow (t : StrictFiniteTree 0) (R : FiniteRealization t.val)
    (v w : Vertex (.inl t.val)) (dir : Bool) (p : ℂ) (a b : ℝ) : Prop :=
  ∃ (δ : R.cusps.lift.group) (l u : ℝ),
    let S := (finiteOriginUnitFrame t R)⁻¹*(δ:SL(2,ℝ))
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) p = Complex.I ∧
    l < u ∧ u ≤ l+1 ∧ Int.fract l = a ∧ Int.fract u = b ∧
    l = finiteOriginKleinRootAbscissa S (finiteOriginKleinDualCenter t R ((if dir then v else w),1)) ∧
    u = finiteOriginKleinRootAbscissa S (finiteOriginKleinDualCenter t R ((if dir then w else v),1)) ∧
    finiteOriginOpenVisitOccupied t R v w 1 δ l u

/-- Project a directed window to its open-window occupancy statement. -/
theorem finiteOriginDirectedPhaseWindow.toPhaseWindow {t : StrictFiniteTree 0} {R : FiniteRealization t.val}
    {v w : Vertex (.inl t.val)} {dir : Bool} {p : ℂ} {a b : ℝ} :
    finiteOriginDirectedPhaseWindow t R v w dir p a b → finiteOriginMarkedVisitPhaseWindow t R v w p a b := by
  rintro ⟨δ,l,u,hMark,hLt,hCap,hStart,hEnd,_,_,hOcc⟩
  exact ⟨δ,l,u,hMark,hLt,hCap,hStart,hEnd,hOcc⟩

/-- The true, jointly Borel tag phases determine open marked intervals
for both physical visits of every original parent-child edge, in the
original quotient and the original primitive root period. -/
theorem exists_finiteOrigin_borel_directed_visit_phases (F : ClassicalFiniteGeometrySource) :
    ∃ f : StrictFiniteTree 0 → Option (List Bool × Option (Fin 3)) → ℝ,
      Measurable (fun q : StrictFiniteTree 0 × Option (List Bool × Option (Fin 3)) => f q.1 q.2) ∧
      (∀ t, f t none = 0) ∧ (∀ t a, f t a ∈ Ico (0:ℝ) 1) ∧
      ∀ (t : StrictFiniteTree 0) (_hN : 2 ≤ t.val.1.numLeaves)
          (v w : Vertex (.inl t.val)) (j k : Fin 3),
        AdjacentSides (.inl t.val) v j w k →
        let R := F.realize t
        let G := finiteOriginKleinTileCorner t R (v,1)
        let read (u : Vertex (.inl t.val)) (i : Fin 3) := f t (finiteOriginRedVertexCornerTag t u i)
        finiteOriginDirectedPhaseWindow t R v w false (G j) (read w (k+1)) (read v j) ∧
        finiteOriginDirectedPhaseWindow t R v w true (G (j+1)) (read v (j+1)) (read w k) := by
  obtain ⟨f,hf,hZero,hRange,hSpec⟩ := exists_finiteOrigin_contour_tag_root_abscissas F
  refine ⟨f,hf,hZero,hRange,fun t hN v w j k hSide => ?_⟩
  let R := F.realize t
  let P := finiteOriginUnitFrame t R
  let G := finiteOriginKleinTileCorner t R (v,1)
  let H := finiteOriginKleinTileCorner t R (w,1)
  let frame (δ : R.cusps.lift.group) := P⁻¹*(δ:SL(2,ℝ))
  let read (u : Vertex (.inl t.val)) (i : Fin 3) := f t (finiteOriginRedVertexCornerTag t u i)
  have hReadRange (u : Vertex (.inl t.val)) (i : Fin 3) : read u i ∈ Ico (0:ℝ) 1 := hRange t _
  have hCubic (u : Vertex (.inl t.val)) (hu : (vertexAngles (.inl t.val) u).isSome)
      (i : Fin 3) : ∃ (δ : R.cusps.lift.group) (y : ℍ),
        finiteOriginKleinDualCenter t R (u,1) = klein y ∧
        kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (frame δ))
          (finiteOriginKleinTileCorner t R (u,1) i) = Complex.I ∧
        read u i = (frame δ • y).re := by
    cases hU : u.val with
    | none => simp [vertexAngles,hU] at hu
    | some p =>
      have hp := u.property
      rw [hU] at hp
      have hU' : u = addressVertex (.inl t.val) p hp := Subtype.ext hU
      obtain ⟨δ,y,hY,hMark,_,hEq⟩ := (hSpec t hN p hp).1 (hU' ▸ hu) i
      refine ⟨δ,y,hU'.symm ▸ hY,hU'.symm ▸ hMark,?_⟩
      change f t (finiteOriginRedVertexCornerTag t u i) = _
      simpa only [finiteOriginRedVertexCornerTag,hU,hu,Option.map_some,ite_true] using hEq
  have hFold (u : Vertex (.inl t.val)) (hu : vertexAngles (.inl t.val) u = none) (i : Fin 3) :
      ∃ δ : R.cusps.lift.group,
        let K := finiteOriginKleinTileCorner t R (u,1)
        let q := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (frame δ)) (K 2)
        kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (frame δ)) (K 0) = Complex.I ∧
        read u i = Int.fract (q.re/(1-q.im)) := by
    cases hU : u.val with
    | none =>
      have hU' : u = (R.leafLabels 0).val := (Subtype.ext hU : u = rootVertex _).trans R.rootLabel.symm
      obtain ⟨hI,hQ⟩ := finiteOrigin_original_old_root_corner_frame t R
      have hI' : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (frame 1))
          (finiteOriginKleinTileCorner t R (u,1) 0) = Complex.I := by
        rw [hU']
        simpa only [frame,Subgroup.coe_one,mul_one] using hI
      have hQ' : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (frame 1))
          (finiteOriginKleinTileCorner t R (u,1) 2) = -Complex.I := by
        rw [hU']
        simpa only [frame,Subgroup.coe_one,mul_one] using hQ
      refine ⟨1,hI',?_⟩
      change f t (finiteOriginRedVertexCornerTag t u i) = Int.fract _
      rw [hQ']
      simpa [finiteOriginRedVertexCornerTag,hU] using hZero t
    | some p =>
      have hp := u.property
      rw [hU] at hp
      have hU' : u = addressVertex (.inl t.val) p hp := Subtype.ext hU
      obtain ⟨δ,hMark,_,hEq⟩ := (hSpec t hN p hp).2 (hU' ▸ hu)
      refine ⟨δ,hU'.symm ▸ hMark,?_⟩
      change f t (finiteOriginRedVertexCornerTag t u i) = Int.fract _
      simpa only [finiteOriginRedVertexCornerTag,hU,hu,Option.map_some,Option.isSome_none,
        Bool.false_eq_true,ite_false] using hU'.symm ▸ hEq
  have hFoldIndependent (u : Vertex (.inl t.val)) (hu : vertexAngles (.inl t.val) u = none)
      (i₀ i₁ : Fin 3) : read u i₀ = read u i₁ := by
    simp [read,finiteOriginRedVertexCornerTag,hu]
  let endpoint (δ : R.cusps.lift.group) (u : Vertex (.inl t.val)) :=
    finiteOriginKleinRootAbscissa (frame δ) (finiteOriginKleinDualCenter t R (u,1))
  have hFinite (δ : R.cusps.lift.group) (u : Vertex (.inl t.val)) (z : ℍ)
      (hZ : finiteOriginKleinDualCenter t R (u,1) = klein z) : endpoint δ u = (frame δ • z).re := by
    dsimp only [endpoint]
    rw [hZ,finiteOriginKleinRootAbscissa_finite]
  have hWindow (dir : Bool) (i : Fin 3) (a b : ℝ) (δ : R.cusps.lift.group) (l r : ℝ)
      (hMarker : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (frame δ)) (G i) = Complex.I)
      (hl : l < r) (hA : Int.fract l = a) (hB : Int.fract r = b)
      (hL : l = endpoint δ (if dir then v else w)) (hR : r = endpoint δ (if dir then w else v))
      (hOcc : finiteOriginOpenVisitOccupied t R v w 1 δ l r) :
      finiteOriginDirectedPhaseWindow t R v w dir (G i) a b := by
    have hb := finiteOrigin_occupied_open_window_width_le_one t R hN v w j k hSide 1 δ (G i)
      (finiteOriginKleinTileCorner_norm t R (v,1) i) l r hMarker hOcc
    exact ⟨δ,l,r,hMarker,hl,hb,hA,hB,hL,hR,hOcc⟩
  have hSome := actual_finiteAtlas_ordinary_side_has_cubic t.val hN v w j k hSide
  cases hv : vertexAngles (.inl t.val) v with
  | none =>
    have hJ : j = 0 := by
      rcases hSide.2 with ⟨p,hp,⟨_,_,hh⟩ | ⟨q,b,hpb,hvQ,_⟩⟩
      · exact hh
      · have hwP := w.property
        rw [hp,hpb] at hwP
        have hvP := v.property
        rw [hvQ] at hvP
        have hV : v = addressVertex (.inl t.val) q hvP := Subtype.ext hvQ
        have hc := original_parent_cubic_of_child_valid t q b hwP hvP
        have hc' := hV.symm ▸ hc
        simp [hv] at hc'
    obtain ⟨ef,hw⟩ := Option.isSome_iff_exists.mp (by simpa only [hv,Option.isSome_none,
      Bool.false_eq_true,false_or] using hSome)
    have hw' : (vertexAngles (.inl t.val) w).isSome := by simp [hw]
    subst j
    let i := R.leafLabels.symm ⟨v,hv⟩
    have hi : (R.leafLabels i).val = v := congrArg Subtype.val (R.leafLabels.apply_symm_apply ⟨v,hv⟩)
    have hAdj : AdjacentSides (.inl t.val) (R.leafLabels i).val 0 w k ∨
        AdjacentSides (.inl t.val) w k (R.leafLabels i).val 0 := by rw [hi]; exact .inl hSide
    obtain ⟨γ,hγ,hPhase⟩ := hFold v hv 0
    have hFoldData := actual_finite_folded_marked_visit_corner_phases_with_endpoints t R hN i w k hAdj ef hw 1
      γ (read v 0) (read w) (hReadRange w)
    simp only [hi] at hFoldData
    obtain ⟨δ,ε,y,hy,hSame,hS,hT,hl,hr,h₀,h₁,h₂,hOS,hOT⟩ :=
      hFoldData hγ hPhase (hCubic w hw')
    have hS' := (finiteOriginOpenVisitOccupied_comm t R w v 1 δ _ _).mp hOS
    have hT' := (finiteOriginOpenVisitOccupied_comm t R w v 1 ε _ _).mp hOT
    have hIdeal : finiteOriginKleinDualCenter t R (v,1) = G 2 := by
      have h := (actual_finite_atlas_plane_eq_dual_support t R (v,1)).2.2
      simpa only [hv] using h
    have hCommon : endpoint ε v = endpoint δ v := by
      dsimp only [endpoint,finiteOriginKleinRootAbscissa]
      rw [hIdeal,hSame]
    have hIdealAb : endpoint δ v = finiteOriginKleinRootAbscissa (frame δ) (G 2) := by
      dsimp only [endpoint]
      rw [hIdeal]
    refine ⟨hWindow false 0 _ _ δ _ _ hS hl h₀ h₁ (hFinite δ w y hy).symm
      hIdealAb.symm hS',hWindow true 1 _ _ ε _ _ hT hr
      (h₁.trans (hFoldIndependent v hv 0 1)) h₂ (hCommon.trans hIdealAb).symm
      (hFinite ε w y hy).symm hT'⟩
  | some ab =>
    have hv' : (vertexAngles (.inl t.val) v).isSome := by simp [hv]
    cases hw : vertexAngles (.inl t.val) w with
    | none =>
      have hK : k = 0 := hSide.1
      subst k
      let i := R.leafLabels.symm ⟨w,hw⟩
      have hi : (R.leafLabels i).val = w := congrArg Subtype.val (R.leafLabels.apply_symm_apply ⟨w,hw⟩)
      have hAdj : AdjacentSides (.inl t.val) (R.leafLabels i).val 0 v j ∨
          AdjacentSides (.inl t.val) v j (R.leafLabels i).val 0 := by rw [hi]; exact .inr hSide
      obtain ⟨γ,hγ,hPhase⟩ := hFold w hw 0
      have hFoldData := actual_finite_folded_marked_visit_corner_phases_with_endpoints t R hN i v j hAdj ab hv 1
        γ (read w 0) (read v) (hReadRange v)
      simp only [hi] at hFoldData
      obtain ⟨δ,ε,y,hy,hSame,hS,hT,hl,hr,h₀,h₁,h₂,hOS,hOT⟩ :=
        hFoldData hγ hPhase (hCubic v hv')
      have hSeam := actual_finite_klein_seam_corners R.geometry.atlas v w j 0 hSide
        (finiteOriginKleinChart t R v) (finiteOriginKleinChart t R w) 1
        (finiteOriginKleinChart_mk t R v) (finiteOriginKleinChart_mk t R w)
      have hS' : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (frame δ)) (G (j+1)) = Complex.I :=
        (congrArg _ (show G (j+1) = H 0 from hSeam.2.1)).trans hS
      have hT' : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (frame ε)) (G j) = Complex.I :=
        (congrArg _ (show G j = H 1 from hSeam.1)).trans hT
      have hIdeal : finiteOriginKleinDualCenter t R (w,1) = H 2 := by
        have h := (actual_finite_atlas_plane_eq_dual_support t R (w,1)).2.2
        simpa only [hw] using h
      have hCommon : endpoint ε w = endpoint δ w := by
        dsimp only [endpoint,finiteOriginKleinRootAbscissa]
        rw [hIdeal,hSame]
      have hIdealAb : endpoint δ w = finiteOriginKleinRootAbscissa (frame δ) (H 2) := by
        dsimp only [endpoint]
        rw [hIdeal]
      exact ⟨hWindow false j _ _ ε _ _ hT' hr (h₁.trans (hFoldIndependent w hw 0 1)) h₂
          (hCommon.trans hIdealAb).symm (hFinite ε v y hy).symm hOT,
        hWindow true (j+1) _ _ δ _ _ hS' hl h₀ h₁ (hFinite δ v y hy).symm hIdealAb.symm hOS⟩
    | some ef =>
      have hw' : (vertexAngles (.inl t.val) w).isSome := by simp [hw]
      obtain ⟨δ,ε,y,z,hy,hz,hS,hT,hl,hr,h₀,h₁,h₂,h₃,hOS,hOT⟩ :=
        actual_finite_cubic_marked_visit_corner_phases_with_centers t R hN v w ab ef hv hw j k hSide 1
          (read v) (read w) (hReadRange v) (hReadRange w) (hCubic v hv') (hCubic w hw')
      exact ⟨hWindow false j _ _ δ _ _ hS hl h₀ h₁ (hFinite δ w z hz).symm (hFinite δ v y hy).symm hOS,
        hWindow true (j+1) _ _ ε _ _ hT hr h₂ h₃ (hFinite ε v y hy).symm (hFinite ε w z hz).symm hOT⟩

/-- The true, jointly Borel tag phases determine open marked intervals
for both physical visits of every original parent-child edge, in the
original quotient and the original primitive root period. -/
theorem exists_finiteOrigin_borel_marked_visit_phases (F : ClassicalFiniteGeometrySource) :
    ∃ f : StrictFiniteTree 0 → Option (List Bool × Option (Fin 3)) → ℝ,
      Measurable (fun q : StrictFiniteTree 0 × Option (List Bool × Option (Fin 3)) => f q.1 q.2) ∧
      (∀ t, f t none = 0) ∧ (∀ t a, f t a ∈ Ico (0:ℝ) 1) ∧
      ∀ (t : StrictFiniteTree 0) (_hN : 2 ≤ t.val.1.numLeaves)
          (v w : Vertex (.inl t.val)) (j k : Fin 3),
        AdjacentSides (.inl t.val) v j w k →
        let R := F.realize t
        let G := finiteOriginKleinTileCorner t R (v,1)
        let read (u : Vertex (.inl t.val)) (i : Fin 3) := f t (finiteOriginRedVertexCornerTag t u i)
        finiteOriginMarkedVisitPhaseWindow t R v w (G j) (read w (k+1)) (read v j) ∧
        finiteOriginMarkedVisitPhaseWindow t R v w (G (j+1)) (read v (j+1)) (read w k) := by
  obtain ⟨f,hf,hZero,hRange,hSpec⟩ := exists_finiteOrigin_borel_directed_visit_phases F
  refine ⟨f,hf,hZero,hRange,fun t hN v w j k hSide => ?_⟩
  obtain ⟨hUp,hDown⟩ := hSpec t hN v w j k hSide
  exact ⟨hUp.toPhaseWindow,hDown.toPhaseWindow⟩

end WP.V5.Brownian.BC
