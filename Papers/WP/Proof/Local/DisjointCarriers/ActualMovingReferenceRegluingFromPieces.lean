import Papers.WP.Proof.Local.DisjointCarriers.ActualMovingReferenceLengthRegluing
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualMovingLengthRegluingFromPieces

/-! The same actual closed homeomorphisms supply both directions of
the variable-length seam construction. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Filter Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers.ReferencePantsGraphFrames

open WP WP.External WP.External.HyperbolicPacking WP.V5.GenuineChildCut
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.CoreCover WP.V5.Local.BorderedSource WP.V5.Local.MarkedReference
open WP.Geometry.HyperbolicModel.Axial GraphSeam

variable {n r : ℕ} {D : MulticurveCutData n r}
  {R : Fin D.components → CofiniteSurfaceGroup}
  {P : ∀ c, PeripheralSystem (R c).val (D.boundaryCount c)}
  {X : Type*} [TopologicalSpace X] {x : X → PositiveLengths r}
  {ρ : ∀ t c, BorderedWP.MarkedRepresentation (P c) (D.boundaryLengths (x t).val c)}
  {τ : X → Fin r → ℝ}
  (F : ∀ t, ReferencePantsGraphFrames D (x t) P (ρ t) (τ t))
  (hρ : ∀ c (a : Deck (R c).val),
    Continuous fun t => (ρ t c).val.hom a)
  (hF : ∀ e, Continuous fun t => (F t).motion e)
  (σ : Fin r × Fin 2 → ℤ) (hσ : ∀ t e, (F t).sign e.1 e.2 = σ e)
  (q : Fin D.components → C(X, PSL2))

local notation "Q[" t "]" => (fun c => q c t)
local notation "A₀" => continuousReferenceLengthAlgebra F hρ hF σ hσ q
local notation "B[" t "]" => (F t).nativeAlgebra Q[t]
local notation "G[" t "]" => (F t).nativeGeometry Q[t]
local notation "K[" t ";" c "]" => closure ((G[t]).interior c)
local notation "V[" e "]" => D.edgeVertex e
local notation "L[" t ";" e ";" a "]" => (q (V[e]) t • conjugateAxis ((F t).frame e.1 e.2) a)
local notation "U[" t ";" c ";" a "]" => (q c t * (ρ t c).val.hom a * (q c t)⁻¹)

open PrescribedGraphFrames (extend_moving_closed_piece extend_moving_closed_piece_apply)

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
    (hM : MovingReferencePieceMaps F q s t M)
    (hContN : ∀ c, ContinuousOn (N c) K[t;c]) (hMapN : ∀ c, MapsTo (N c) K[t;c] K[s;c])
    (hNM : ∀ c, EqOn (N c ∘ M c) id K[s;c]) (hMN : ∀ c, EqOn (M c ∘ N c) id K[t;c]) :
    MovingReferencePieceMaps F q t s N := by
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
  (hPaths : ∀ a b, ∃ z : Word (continuousReferenceLengthAlgebra F hρ hF σ hσ q) a b, z.eval = 1)

/-- Genuine closed moving piece homeomorphisms with the prescribed exact
word and arclength matches assemble into a positive ambient marking. -/
theorem exists_actual_reference_moving_regluing_from_closed_homeomorphs
    (hGerms : ∀ u : X, @ReferenceClosedChamberGerms (Fin D.components) (Fin r × Fin 2)
      ((F u).nativeAlgebra (fun c => q c u)) ((F u).nativeGeometry (fun c => q c u)))
    (s t : X)
    (H : ∀ c, K[s;c] ≃ₜ K[t;c])
    (hM : MovingReferencePieceMaps F q s t (fun c => extend_moving_closed_piece (H c)))
    (P₀ : ℍ ≃ₜ ℍ) (hP₀ : IsotopicToIdentity P₀)
    (z : ℍ) (hz : z ∈ (G[s]).interior root)
    (hGerm : ∀ᶠ y in 𝓝 z, extend_moving_closed_piece (H root) y = P₀ y) :
    let E := referenceLengthGraphBetween F hρ hF σ hσ q root hPaths s t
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
  exact exists_actual_reference_moving_length_regluing F hρ hF σ hσ q root hPaths s t _ hGerms N
    hM hN hNM hMN P₀ hP₀ z hz hGerm

end WP.V5.Stage1.DisjointCarriers.ReferencePantsGraphFrames
