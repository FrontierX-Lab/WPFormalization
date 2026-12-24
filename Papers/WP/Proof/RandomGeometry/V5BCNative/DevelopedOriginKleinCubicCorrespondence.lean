import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinOrientedIncidence
import Papers.WP.Proof.Geometry.KleinClosedDiskGroupAction

/-! The transported ideal corner sets give a bijection of the actual
developed cubic tiles in both directions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet

namespace WP.V5.Brownian.BC
open Common WP.V5.Brownian.BC.Geometry WP.V5.Local WP.V5.Local.Representation

/-- Developed cubic tiles of one actual original finite realization. -/
def FiniteOriginCubicAtlasIndex (t : StrictFiniteTree 0) (R : FiniteRealization t.val) :=
  {D : Vertex (.inl t.val) × R.cusps.lift.group // (vertexAngles (.inl t.val) D.1).isSome}

/-- The set of ideal corners identifies the actual developed atlas tile,
including its original deck translate. -/
theorem actual_origin_atlas_tile_index_eq_of_corner_set (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (B C : Vertex (.inl t.val) × R.cusps.lift.group)
    (h : range (finiteOriginKleinTileCorner t R B) = range (finiteOriginKleinTileCorner t R C)) :
    B = C := by
  have hTiles : finiteOriginKleinAtlasTile t R B = finiteOriginKleinAtlasTile t R C := by
    change ball (0 : ℂ) 1 ∩ convexHull ℝ (range (finiteOriginKleinTileCorner t R B)) =
      ball (0 : ℂ) 1 ∩ convexHull ℝ (range (finiteOriginKleinTileCorner t R C))
    rw [h]
  obtain ⟨p,hp⟩ := finiteOriginKleinAtlasTile_interior_nonempty t R B
  have hp' := hp
  rw [hTiles] at hp'
  by_contra hNe
  exact Set.disjoint_left.mp (finiteOriginKleinAtlasTiles_interiors_disjoint t R hNe) hp hp'

/-- The actual cubic match can be selected from the transported ideal
corner set alone. -/
theorem actual_origin_cubic_atlas_match (t s : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (S : FiniteRealization s.val)
    (hN : 2 ≤ t.val.1.numLeaves) (hN' : 2 ≤ s.val.1.numLeaves)
    (A : SL(2, ℝ)) (e : R.cusps.lift.group ≃* S.cusps.lift.group)
    (he : ∀ (a : R.cusps.lift.group) (z : ℍ),
      (e a : SL(2, ℝ)) • (A • z) = A • ((a : SL(2, ℝ)) • z))
    (D : FiniteOriginCubicAtlasIndex t R) :
    let i : Fin (t.val.1.numLeaves + 2) := ⟨t.val.1.numLeaves + 1, by omega⟩
    let j : Fin (s.val.1.numLeaves + 2) := ⟨s.val.1.numLeaves + 1, by omega⟩
    let C := R.cusps.atlas.scaling (R.cusps.labels i)
    let C' := S.cusps.atlas.scaling (S.cusps.labels j)
    let K := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ A)
    K (originKleinPole C⁻¹) = originKleinPole C'⁻¹ →
    ∃! D' : FiniteOriginCubicAtlasIndex s S,
      range (finiteOriginKleinTileCorner s S D'.val) =
        K '' range (finiteOriginKleinTileCorner t R D.val) := by
  intro i j C C' K hPole
  rcases D with ⟨⟨v,d⟩,hD⟩
  cases hAngles : vertexAngles (.inl t.val) v with
  | none =>
    change (vertexAngles (.inl t.val) v).isSome at hD
    simp [hAngles] at hD
  | some ab =>
    let Q := finiteOriginKleinChart t R v
    obtain ⟨y,hyR,hyI,_,_⟩ := actual_finite_cubic_tile_plane_eq_support t R v ab
      hAngles Q (finiteOriginKleinChart_mk t R v) d
    obtain ⟨D',⟨⟨ab',y',hD',_,_,_⟩,hCorners⟩,_⟩ :=
      actual_origin_cubic_atlas_index_transport t s R S hN hN' A e he (v,d) ab
        hAngles y hyR hyI hPole
    have hCubic : (vertexAngles (.inl s.val) D'.1).isSome := by simp [hD']
    refine ⟨⟨D',hCubic⟩,hCorners,?_⟩
    intro W hw
    apply Subtype.ext
    exact actual_origin_atlas_tile_index_eq_of_corner_set s S W.val D' (hw.trans hCorners.symm)

private theorem origin_cubic_atlas_inverse_image (t s : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (S : FiniteRealization s.val) (A : SL(2, ℝ))
    (D : FiniteOriginCubicAtlasIndex t R) (D' : FiniteOriginCubicAtlasIndex s S) :
    let g := Matrix.SpecialLinearGroup.mapGL ℝ A
    let U := range (finiteOriginKleinTileCorner t R D.val)
    let V := range (finiteOriginKleinTileCorner s S D'.val)
    V = kleinAction g '' U ↔ U = kleinAction g⁻¹ '' V := by
  intro g U V
  have hU : U ⊆ closedBall (0 : ℂ) 1 := by
    rintro _ ⟨k,rfl⟩
    rw [mem_closedBall,dist_zero_right,finiteOriginKleinTileCorner_norm]
  have hV : V ⊆ closedBall (0 : ℂ) 1 := by
    rintro _ ⟨k,rfl⟩
    rw [mem_closedBall,dist_zero_right,finiteOriginKleinTileCorner_norm]
  have hImage (g : GL (Fin 2) ℝ) (T : Set ℂ) (hT : T ⊆ closedBall (0 : ℂ) 1) :
      T = kleinAction g⁻¹ '' (kleinAction g '' T) := by
    rw [Set.image_image]
    ext z
    constructor
    · intro hz
      exact ⟨z,hz,kleinAction_inv_closedDisk g (hT hz)⟩
    · rintro ⟨x,hx,rfl⟩
      simpa only [kleinAction_inv_closedDisk g (hT hx)] using hx
  constructor
  · intro h
    rw [h]
    exact hImage g U hU
  · intro h
    rw [h]
    simpa only [inv_inv] using hImage g⁻¹ V hV

/-- The actual marked-origin isometry gives mutually inverse matches of
developed cubic tiles, expressed by the original ideal corner sets. -/
theorem actual_origin_cubic_atlas_bijective_match (t s : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (S : FiniteRealization s.val)
    (hN : 2 ≤ t.val.1.numLeaves) (hN' : 2 ≤ s.val.1.numLeaves)
    (A : SL(2, ℝ)) (e : R.cusps.lift.group ≃* S.cusps.lift.group)
    (he : ∀ (a : R.cusps.lift.group) (z : ℍ),
      (e a : SL(2, ℝ)) • (A • z) = A • ((a : SL(2, ℝ)) • z)) :
    let i : Fin (t.val.1.numLeaves + 2) := ⟨t.val.1.numLeaves + 1, by omega⟩
    let j : Fin (s.val.1.numLeaves + 2) := ⟨s.val.1.numLeaves + 1, by omega⟩
    let C := R.cusps.atlas.scaling (R.cusps.labels i)
    let C' := S.cusps.atlas.scaling (S.cusps.labels j)
    let g := Matrix.SpecialLinearGroup.mapGL ℝ A
    kleinAction g (originKleinPole C⁻¹) = originKleinPole C'⁻¹ →
    ∃ E : FiniteOriginCubicAtlasIndex t R ≃ FiniteOriginCubicAtlasIndex s S,
      ∀ D, range (finiteOriginKleinTileCorner s S (E D).val) =
        kleinAction g '' range (finiteOriginKleinTileCorner t R D.val) := by
  intro i j C C' g hPole
  have hInvPole : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ A⁻¹) (originKleinPole C'⁻¹) =
      originKleinPole C⁻¹ := by
    rw [←hPole,map_inv]
    exact kleinAction_inv_closedDisk g
      (mem_closedBall.mpr (by rw [dist_zero_right,originKleinPole_norm]))
  have hInv (b : S.cusps.lift.group) (z : ℍ) :
      (e.symm b : SL(2, ℝ)) • (A⁻¹ • z) = A⁻¹ • ((b : SL(2, ℝ)) • z) := by
    apply MulAction.injective A
    change A • ((e.symm b : SL(2, ℝ)) • (A⁻¹ • z)) = A • (A⁻¹ • ((b : SL(2, ℝ)) • z))
    rw [smul_inv_smul]
    have h := he (e.symm b) (A⁻¹ • z)
    rw [e.apply_symm_apply,smul_inv_smul] at h
    exact h.symm
  let P (D : FiniteOriginCubicAtlasIndex t R) (D' : FiniteOriginCubicAtlasIndex s S) :=
    range (finiteOriginKleinTileCorner s S D'.val) =
      kleinAction g '' range (finiteOriginKleinTileCorner t R D.val)
  have hForward (D : FiniteOriginCubicAtlasIndex t R) : ∃! D', P D D' :=
    actual_origin_cubic_atlas_match t s R S hN hN' A e he D hPole
  have hBackward (D' : FiniteOriginCubicAtlasIndex s S) : ∃! D, P D D' := by
    obtain ⟨D,hD,hUnique⟩ :=
      actual_origin_cubic_atlas_match s t S R hN' hN A⁻¹ e.symm hInv D' hInvPole
    have hTurn (B : FiniteOriginCubicAtlasIndex t R) : P B D' ↔
        range (finiteOriginKleinTileCorner t R B.val) =
          kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ A⁻¹) ''
            range (finiteOriginKleinTileCorner s S D'.val) := by
      rw [map_inv]
      exact origin_cubic_atlas_inverse_image t s R S A B D'
    exact ⟨D,(hTurn D).mpr hD,fun B hB => hUnique B ((hTurn B).mp hB)⟩
  let f (D : FiniteOriginCubicAtlasIndex t R) := (hForward D).exists.choose
  let k (D' : FiniteOriginCubicAtlasIndex s S) := (hBackward D').exists.choose
  have hf (D : FiniteOriginCubicAtlasIndex t R) : P D (f D) := (hForward D).exists.choose_spec
  have hk (D' : FiniteOriginCubicAtlasIndex s S) : P (k D') D' := (hBackward D').exists.choose_spec
  refine ⟨⟨f,k,?_,?_⟩,hf⟩
  · intro D
    exact (hBackward (f D)).unique (hk (f D)) (hf D)
  · intro D'
    exact (hForward (k D')).unique (hf (k D')) (hk D')

end WP.V5.Brownian.BC
