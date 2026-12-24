import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginMarkedArcWindows
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginMarkedFoldedVisits
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginPhysicalVisitSeparation

/-! The true open contour windows are occupied by their actual finite
dual-edge points in the marked root lift. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

open Set
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicMargulis

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation

/-- The actual open points of the specified original dual edge. -/
def finiteOriginOpenDualEdge (t : StrictFiniteTree 0) (R : FiniteRealization t.val)
    (v w : Vertex (.inl t.val)) (d : R.cusps.lift.group) : Set ℍ :=
  let a := finiteOriginKleinDualCenter t R (v,d)
  let b := finiteOriginKleinDualCenter t R (w,d)
  {z | klein z ∈ segment ℝ a b ∧ klein z ≠ a ∧ klein z ≠ b}

/-- A physical open interval is occupied by the marked original
dual-edge visit in this precise original root lift. -/
def finiteOriginOpenVisitOccupied (t : StrictFiniteTree 0) (R : FiniteRealization t.val)
    (v w : Vertex (.inl t.val)) (d δ : R.cusps.lift.group) (a b : ℝ) : Prop :=
  let P := finiteOriginUnitFrame t R
  let S := P⁻¹*(δ:SL(2,ℝ))
  ∀ x ∈ Ioo a b, ∃ z ∈ finiteOriginOpenDualEdge t R v w d,
    S • z ∈ frontier (originHeightCell R.cusps.lift.group P) ∧ (S • z).re = x

/-- Two occupied open windows that agree in phase belong to the same
edge and same marked visit. A single physical visit does not repeat any
point of the original period inside its open window. -/
theorem finiteOrigin_occupied_open_windows_period_separate (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves)
    (v w v' w' : Vertex (.inl t.val)) (j k j' k' : Fin 3)
    (h : AdjacentSides (.inl t.val) v j w k) (h' : AdjacentSides (.inl t.val) v' j' w' k')
    (d δ ε : R.cusps.lift.group) (p q : ℂ) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (a b a' b' : ℝ)
    (hS : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ ((finiteOriginUnitFrame t R)⁻¹*(δ:SL(2,ℝ)))) p =
        Complex.I)
    (hT : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ ((finiteOriginUnitFrame t R)⁻¹*(ε:SL(2,ℝ)))) q =
        Complex.I)
    (hA : finiteOriginOpenVisitOccupied t R v w d δ a b)
    (hB : finiteOriginOpenVisitOccupied t R v' w' d ε a' b') :
    ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a' b', ∀ m : ℤ, y = x+(m:ℝ) →
      v = v' ∧ w = w' ∧ p = q ∧ (δ = ε → x = y ∧ m = 0) := by
  intro x hx y hy m hxy
  obtain ⟨z,hz,hZ,hX⟩ := hA x hx
  obtain ⟨u,hu,hU,hY⟩ := hB y hy
  have hPhase :
      (((finiteOriginUnitFrame t R)⁻¹*(ε:SL(2,ℝ))) • u).re =
        (((finiteOriginUnitFrame t R)⁻¹*(δ:SL(2,ℝ))) • z).re+(m:ℝ) :=
    hY.trans (hxy.trans (congrArg (fun r : ℝ => r+(m:ℝ)) hX.symm))
  obtain ⟨hv,hw,_,hEq,hN₀⟩ := actual_finite_open_marked_red_visits_period_separate t R hN
    v w v' w' j k j' k' h h' d δ ε z u p q hp hq m hz hu hZ hU hS hT hPhase
  refine ⟨hv,hw,hEq,fun hm => ⟨?_,hN₀ hm⟩⟩
  rw [hN₀ hm,Int.cast_zero,add_zero] at hxy
  exact hxy.symm

/-- An occupied original marked open visit has length at most one cusp
period. Its two boundary points need not themselves be in the red graph. -/
theorem finiteOrigin_occupied_open_window_width_le_one (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves)
    (v w : Vertex (.inl t.val)) (j k : Fin 3)
    (hSide : AdjacentSides (.inl t.val) v j w k)
    (d δ : R.cusps.lift.group) (q : ℂ) (hq : ‖q‖ = 1) (a b : ℝ)
    (hS : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ ((finiteOriginUnitFrame t R)⁻¹*(δ:SL(2,ℝ)))) q =
        Complex.I)
    (hA : finiteOriginOpenVisitOccupied t R v w d δ a b) : b ≤ a+1 := by
  by_contra! h
  let x := (a+b-1)/2
  have hx : x ∈ Ioo a b := ⟨by dsimp [x]; linarith only [h],by dsimp [x]; linarith only [h]⟩
  have hy : x+1 ∈ Ioo a b := ⟨by dsimp [x]; linarith only [h],by dsimp [x]; linarith only [h]⟩
  have h₁ := finiteOrigin_occupied_open_windows_period_separate t R hN v w v w
    j k j k hSide hSide d δ δ q q hq hq a b a b hS hS hA hA x hx (x+1) hy 1 (by norm_num)
  exact one_ne_zero ((h₁.2.2.2 rfl).2)

/-- The two increasing windows of a genuine cubic-cubic edge are
occupied by its corresponding open dual-edge points. -/
theorem actual_finite_cubic_marked_open_visits_occupied (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves)
    (v w : Vertex (.inl t.val)) (ab ef : ℝ × ℝ)
    (hv : vertexAngles (.inl t.val) v = some ab)
    (hw : vertexAngles (.inl t.val) w = some ef)
    (j k : Fin 3) (hSide : AdjacentSides (.inl t.val) v j w k)
    (d δ ε : R.cusps.lift.group) (y z : ℍ)
    (hy : finiteOriginKleinDualCenter t R (v,d) = klein y)
    (hz : finiteOriginKleinDualCenter t R (w,d) = klein z) :
    let P := finiteOriginUnitFrame t R
    let G := finiteOriginKleinTileCorner t R (v,d)
    let S := P⁻¹*(δ:SL(2,ℝ))
    let T := P⁻¹*(ε:SL(2,ℝ))
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) (G j) = Complex.I →
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ T) (G (j+1)) = Complex.I →
    finiteOriginOpenVisitOccupied t R v w d δ (S • z).re (S • y).re ∧
      finiteOriginOpenVisitOccupied t R v w d ε (T • y).re (T • z).re := by
  intro P G S T hS hT
  obtain ⟨_,_,_,_,hIm₀,hIm₁⟩ :=
    actual_finite_cubic_seam_marked_root_visit_intervals t R hN v w ab ef hv hw
      j k hSide d δ ε y z hy hz hS hT
  obtain ⟨_,hRed⟩ := actual_finite_ordinary_seam_marked_root_red_arc t R hN v w j k hSide d δ ε hS hT
  have hOpen (A : SL(2,ℝ)) (x : ℝ) (u : ℍ)
      (hu : klein u ∈ segment ℝ (klein y) (klein z))
      (hRe : (A • u).re = x) (hNeverY : x ≠ (A • y).re) (hNeverZ : x ≠ (A • z).re) :
      u ∈ finiteOriginOpenDualEdge t R v w d := by
    change klein u ∈ segment ℝ _ _ ∧ klein u ≠ _ ∧ klein u ≠ _
    rw [hy,hz]
    refine ⟨hu,fun he => ?_,fun he => ?_⟩
    · exact hNeverY (hRe.symm.trans (congrArg (fun p : ℍ => (A • p).re) (klein_injective he)))
    · exact hNeverZ (hRe.symm.trans (congrArg (fun p : ℍ => (A • p).re) (klein_injective he)))
  constructor
  · intro x hx
    obtain ⟨u,hu,hX⟩ := hIm₀.symm ▸ (show x ∈ Icc (S • z).re (S • y).re from ⟨hx.1.le,hx.2.le⟩)
    exact ⟨u,hOpen S x u hu hX hx.2.ne hx.1.ne', (hRed u (by rwa [hy,hz])).1,hX⟩
  · intro x hx
    obtain ⟨u,hu,hX⟩ := hIm₁.symm ▸ (show x ∈ Icc (T • y).re (T • z).re from ⟨hx.1.le,hx.2.le⟩)
    exact ⟨u,hOpen T x u hu hX hx.1.ne' hx.2.ne, (hRed u (by rwa [hy,hz])).2.1,hX⟩

/-- Reversing the names of the physical edge's endpoints does not
change the open set used to certify occupancy by a marked visit. -/
theorem finiteOriginOpenVisitOccupied_comm (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (v w : Vertex (.inl t.val))
    (d δ : R.cusps.lift.group) (a b : ℝ) :
    finiteOriginOpenVisitOccupied t R v w d δ a b ↔
      finiteOriginOpenVisitOccupied t R w v d δ a b := by
  have h : finiteOriginOpenDualEdge t R v w d = finiteOriginOpenDualEdge t R w v d := by
    ext z
    let p := finiteOriginKleinDualCenter t R (v,d)
    let q := finiteOriginKleinDualCenter t R (w,d)
    change (klein z ∈ segment ℝ p q ∧ klein z ≠ p ∧ klein z ≠ q) ↔
      (klein z ∈ segment ℝ q p ∧ klein z ≠ q ∧ klein z ≠ p)
    rw [segment_symm ℝ p q]
    exact and_congr_right (fun _ => and_comm)
  unfold finiteOriginOpenVisitOccupied
  rw [h]

/-- Both visits to an actual folded leaf have their whole open
windows occupied by the genuine finite points of its dual ray. -/
theorem actual_finite_folded_marked_open_visits_occupied (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves)
    (i : Fin (t.val.1.numLeaves+1)) (w : Vertex (.inl t.val)) (k : Fin 3)
    (hSide : AdjacentSides (.inl t.val) (R.leafLabels i).val 0 w k ∨
      AdjacentSides (.inl t.val) w k (R.leafLabels i).val 0)
    (ab : ℝ × ℝ) (hw : vertexAngles (.inl t.val) w = some ab)
    (d δ : R.cusps.lift.group) (y : ℍ)
    (hy : finiteOriginKleinDualCenter t R (w,d) = klein y) :
    let P := finiteOriginUnitFrame t R
    let v := (R.leafLabels i).val
    let H := finiteOriginKleinTileCorner t R (w,d)
    let G := finiteOriginKleinTileCorner t R (v,d)
    let S := P⁻¹*(δ:SL(2,ℝ))
    let q := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) (G 2)
    let r := q.re/(1-q.im)
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) (H (k+1)) = Complex.I →
    ∃ ε : R.cusps.lift.group, let T := P⁻¹*(ε:SL(2,ℝ))
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ T) (H k) = Complex.I ∧
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ T) (G 2) = q ∧ q ≠ Complex.I ∧
      (S • y).re < r ∧ r < (T • y).re ∧
      finiteOriginOpenVisitOccupied t R w v d δ (S • y).re r ∧
      finiteOriginOpenVisitOccupied t R w v d ε r (T • y).re := by
  intro P v H G S q r hInf
  obtain ⟨ε,hT,hShared,hFinite,hL,hR,hRed,hImg₀,hImg₁⟩ :=
    actual_finite_folded_marked_root_visit_intervals t R hN i w k hSide ab hw d δ y hy hInf
  let T := P⁻¹*(ε:SL(2,ℝ))
  have hv : vertexAngles (.inl t.val) v = none := (R.leafLabels i).property
  have hIdeal : finiteOriginKleinDualCenter t R (v,d) = G 2 := by
    have h := (actual_finite_atlas_plane_eq_dual_support t R (v,d)).2.2
    simpa only [hv] using h
  let E := klein ⁻¹' segment ℝ (klein y) (G 2)
  have hOpen (A : SL(2,ℝ)) (x : ℝ) (u : ℍ) (hu : u ∈ E)
      (hRe : (A • u).re = x) (hne : x ≠ (A • y).re) :
      u ∈ finiteOriginOpenDualEdge t R w v d := by
    change klein u ∈ segment ℝ _ _ ∧ klein u ≠ _ ∧ klein u ≠ _
    rw [hy,hIdeal]
    refine ⟨hu,fun he => ?_,fun he => ?_⟩
    · exact hne (hRe.symm.trans (congrArg (fun p : ℍ => (A • p).re) (klein_injective he)))
    · exact (klein_norm_lt_one u).ne (he ▸ finiteOriginKleinTileCorner_norm t R (v,d) 2)
  refine ⟨ε,hT,hShared,hFinite,hL,hR,?_,?_⟩
  · intro x hx
    obtain ⟨u,hu,hx'⟩ := hImg₀.symm ▸
      (show x ∈ Ico (S • y).re r from ⟨hx.1.le,hx.2⟩)
    exact ⟨u,hOpen S x u hu hx' hx.1.ne', (hRed u hu).1,hx'⟩
  · intro x hx
    obtain ⟨u,hu,hx'⟩ := hImg₁.symm ▸
      (show x ∈ Ioc r (T • y).re from ⟨hx.1,hx.2.le⟩)
    exact ⟨u,hOpen T x u hu hx' hx.2.ne, (hRed u hu).2,hx'⟩

end WP.V5.Brownian.BC
