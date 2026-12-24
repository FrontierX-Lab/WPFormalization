import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualMovingLengthRegluing

/-! The same actual closed homeomorphisms supply both directions of
the variable-length seam construction. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Filter Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames

open WP WP.External WP.External.HyperbolicPacking WP.V5.GenuineChildCut
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.CoreCover WP.V5.Local.BorderedSource WP.V5.Local.MarkedReference
open WP.Geometry.HyperbolicModel.Axial GraphSeam

universe u v w

variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {A : HyperbolicCurveGeometry.{u, v, w} G} {B : AmbientRealization A}
  {hc : CompleteAmbient B} {S : SourceBundle B hc} {W₀ : ClassicalWPSource S}
  {n r : ℕ} {D : MulticurveCutData n r} {st : ∀ c, Stable (D.genus c) (D.boundaryCount c)}
  {X : Type*} [TopologicalSpace X] {x : X → PositiveLengths r}
  {ρ : ∀ t c, PieceRepresentation W₀ D st (x t).val c} {τ : X → Fin r → ℝ}
  (F : ∀ t, PrescribedGraphFrames W₀ D st (x t) (ρ t) (τ t))
  (hρ : ∀ c (a : Deck (W₀.typeData (D.genus c) (D.boundaryCount c) (st c)).reference.val),
    Continuous fun t => (ρ t c).val.hom a)
  (hF : ∀ e, Continuous fun t => (F t).motion e)
  (σ : Fin r × Fin 2 → ℤ) (hσ : ∀ t e, (F t).sign e.1 e.2 = σ e)
  (q : Fin D.components → C(X, PSL2))

local notation "Q[" t "]" => (fun c => q c t)
local notation "A₀" => continuousPrescribedLengthAlgebra F hρ hF σ hσ q
local notation "B[" t "]" => (F t).nativeAlgebra Q[t]
local notation "G[" t "]" => (F t).nativeGeometry Q[t]
local notation "K[" t ";" c "]" => closure ((G[t]).interior c)
local notation "V[" e "]" => D.edgeVertex e
local notation "L[" t ";" e ";" a "]" => (q (V[e]) t • conjugateAxis ((F t).frame e.1 e.2) a)
local notation "U[" t ";" c ";" a "]" => (q c t * (ρ t c).val.hom a * (q c t)⁻¹)

/-- Regard a homeomorphism of the actual closed pieces as a map on the
plane for use in the seam gluing lemma. -/
def extend_moving_closed_piece {C D : Set ℍ} (h : C ≃ₜ D) : ℍ → ℍ :=
  Function.extend Subtype.val (fun x => (h x).val) id

theorem extend_moving_closed_piece_apply {C D : Set ℍ} (h : C ≃ₜ D) {z : ℍ} (hz : z ∈ C) :
    extend_moving_closed_piece h z = (h ⟨z,hz⟩).val :=
  (Subtype.val_injective.extend_apply (fun x => (h x).val) id ⟨z,hz⟩)

private theorem extend_closed_piece_map_continuousOn {C D : Set ℍ} (h : C ≃ₜ D) :
    ContinuousOn (extend_moving_closed_piece h) C := by
  rw [continuousOn_iff_continuous_domRestrict]
  have he : C.domRestrict (extend_moving_closed_piece h) = fun z => (h z).val :=
    funext fun z => extend_moving_closed_piece_apply h z.property
  rw [he]
  exact continuous_subtype_val.comp h.continuous

private theorem extend_closed_piece_map_mapsTo {C D : Set ℍ} (h : C ≃ₜ D) :
    MapsTo (extend_moving_closed_piece h) C D := by
  intro z hz
  rw [extend_moving_closed_piece_apply h hz]
  exact (h ⟨z,hz⟩).property

private theorem extend_closed_piece_map_inverse {C D : Set ℍ} (h : C ≃ₜ D) :
    EqOn (extend_moving_closed_piece h.symm ∘ extend_moving_closed_piece h) id C := by
  intro z hz
  change extend_moving_closed_piece h.symm (extend_moving_closed_piece h z) = z
  rw [extend_moving_closed_piece_apply h hz,
    extend_moving_closed_piece_apply h.symm (h ⟨z,hz⟩).property]
  exact congrArg Subtype.val (h.symm_apply_apply ⟨z,hz⟩)

private theorem moving_named_axis_mem_closed_piece (t : X) (e : Fin r × Fin 2) (a : ℝ) :
    L[t;e;a] ∈ K[t;V[e]] := by
  have hMem : L[t;e;a] ∈ (F t).placedAxis Q[t] e := ⟨_,mem_range_self a,rfl⟩
  change L[t;e;a] ∈ closure (placedInterior (ρ := ρ t) Q[t] (V[e]))
  rw [placedInterior_closure]
  exact (F t).placedAxis_subset_closedCore Q[t] e hMem

private theorem moving_length_piece_maps_inverse (s t : X) (M N : Fin D.components → ℍ → ℍ)
    (hM : MovingLengthPieceMaps F q s t M)
    (hContN : ∀ c, ContinuousOn (N c) K[t;c]) (hMapN : ∀ c, MapsTo (N c) K[t;c] K[s;c])
    (hNM : ∀ c, EqOn (N c ∘ M c) id K[s;c]) (hMN : ∀ c, EqOn (M c ∘ N c) id K[t;c]) :
    MovingLengthPieceMaps F q t s N := by
  refine ⟨hContN,hMapN,?_,?_,?_⟩
  · intro c a y hy
    let z := N c y
    have hz := hMapN c hy
    let j : (B[s]).group c := ⟨U[s;c;a],⟨_,⟨a,rfl⟩,rfl⟩⟩
    have hJ := Word.closed_core_preserved (G[s]) c j hz
    have hMY : M c z = y := hMN c hy
    have h := hM.vertex c a z hz
    rw [hMY] at h
    rw [← h]
    exact hNM c hJ
  · intro e a
    let b := ((x s).val e / (x t).val e) * a
    have hm := hM.sideZero e b
    have hb : ((x t).val e / (x s).val e) * b = a := by
      dsimp [b]
      field_simp [(x s).property e |>.ne', (x t).property e |>.ne']
    rw [hb] at hm
    rw [← hm]
    exact hNM _ (moving_named_axis_mem_closed_piece F q s (e, 0) b)
  · intro e a
    let k := (x s).val e / (x t).val e
    let b := k * a + τ s e - k * τ t e
    have hm := hM.sideOne e b
    have hb : ((x t).val e / (x s).val e) * b + τ t e -
        ((x t).val e / (x s).val e) * τ s e = a := by
      dsimp [b,k]
      field_simp [(x s).property e |>.ne', (x t).property e |>.ne']
      ring
    rw [hb] at hm
    rw [← hm]
    exact hNM _ (moving_named_axis_mem_closed_piece F q s (e, 1) b)

variable (root : Fin D.components)
  (hPaths : ∀ a b, ∃ z : Word (continuousPrescribedLengthAlgebra F hρ hF σ hσ q) a b, z.eval = 1)

/-- Genuine closed moving piece homeomorphisms with the prescribed exact
word and arclength matches assemble into a positive ambient marking. -/
theorem exists_actual_moving_length_regluing_from_closed_homeomorphs
    (hRoot : q root = 1) (s t : X)
    (H : ∀ c, K[s;c] ≃ₜ K[t;c])
    (hM : MovingLengthPieceMaps F q s t (fun c => extend_moving_closed_piece (H c)))
    (P₀ : ℍ ≃ₜ ℍ) (hP₀ : IsotopicToIdentity P₀)
    (z : ℍ) (hz : z ∈ (G[s]).interior root)
    (hGerm : ∀ᶠ y in 𝓝 z, extend_moving_closed_piece (H root) y = P₀ y) :
    let E := prescribedLengthGraphBetween F hρ hF σ hσ q root hPaths s t
    ∃ T : ℍ ≃ₜ ℍ, IsotopicToIdentity T ∧
      (∀ c, EqOn T (extend_moving_closed_piece (H c)) K[s;c]) ∧
      ∀ (j : generated B[s]) (a : ℍ), T (j.val • a) = (E j).val • T a := by
  let N (c : Fin D.components) := extend_moving_closed_piece (H c).symm
  have hNM (c : Fin D.components) := extend_closed_piece_map_inverse (H c)
  have hMN (c : Fin D.components) :
      EqOn (extend_moving_closed_piece (H c) ∘ N c) id K[t;c] := by
    simpa only [N,Homeomorph.symm_symm] using extend_closed_piece_map_inverse (H c).symm
  have hN := moving_length_piece_maps_inverse F q s t _ N hM
    (fun c => extend_closed_piece_map_continuousOn (H c).symm)
    (fun c => extend_closed_piece_map_mapsTo (H c).symm) hNM hMN
  exact exists_actual_moving_length_regluing F hρ hF σ hσ q root hPaths s t _ hRoot N
    hM hN hNM hMN P₀ hP₀ z hz hGerm

end WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames
