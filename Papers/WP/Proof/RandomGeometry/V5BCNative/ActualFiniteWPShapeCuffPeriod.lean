import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPShapeCuspWordSeams
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNLocalMarkedPeriod

/-! Shared actual ideal vertices and the true closing cuff translate supply
the complete normalized peripheral identifications for the finite strip. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Filter
open scoped Topology MatrixGroups UpperHalfPlane
open WP.V5.RootedHolonomy.PositiveFrame (project)
open WP.Geometry.HyperbolicModel.Axial (diagonal)
open WP.Geometry.HyperbolicModel.Axial.AxisClassification (unipotent)
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Brownian.BC.Geometry WP.V5.Brownian.BC.Common WP.V5.Brownian.BC.VertexRoot
open WP.Geometry.HyperbolicGaussBonnet

namespace WP.V5.Brownian.BC.FiniteForestGeometry

/-- The literal original shape word in the chosen PSL axial frame. -/
def actualFiniteShapeAxialWord {s : Shape} (z : Coordinates s) (F : SL(2, ℝ))
    (b : FreeGroup (LeafIndex s)) : PSL(2, ℝ) :=
  project (F⁻¹ * actualFiniteShapeRelativeWordSL s z b * F)

private theorem finite_shape_axial_word_conj {s : Shape} (z : Coordinates s) (F : SL(2, ℝ))
    (b c : FreeGroup (LeafIndex s)) :
    actualFiniteShapeAxialWord z F (b*c*b⁻¹) =
      actualFiniteShapeAxialWord z F b * actualFiniteShapeAxialWord z F c *
        (actualFiniteShapeAxialWord z F b)⁻¹ := by
  simp only [actualFiniteShapeAxialWord,actualFiniteShapeRelativeWordSL,map_mul,map_inv]
  group

variable {s : Shape} {x : Coordinates s} (hx : StrictAdmissible 0 s x)
  [inst : ∀ y : Coordinates s, Fintype (Vertex (.inl ⟨s, y⟩))]
  (R : ActualFiniteNormalizedRealization ⟨⟨s, x⟩, hx⟩) (i : Fin (s.numLeaves + 2))

local notation "S" => R.val.cusps
local notation "Δ" => actualGroup R.val.geometry.atlas R.val.geometry.holonomy
local notation "Cell" => ActualOriginQuotientFanCell S i
local notation "Contact[" a "]" => ActualOriginAxialBaseWallContacts S i a
local notation "Exit" => ActualOriginContactCuspJets.exitCorners

set_option maxHeartbeats 1400000 in
-- The fixed cusp words and moving cusp atlas use the same dependent shape realization.
/-- The actual local cuff contraction follows from the physical contacts,
with only their base shared-corner and closing-corner relations. There is
no independent choice of moving parabolic peripheral at a seam. -/
theorem actual_finite_shape_cuff_contact_contraction
    (a : PSLAxis Δ) [Fintype Cell] [DecidableEq Cell] [Fintype Contact[a]]
    {N : ℕ} (e : Fin (N + 1) ≃ Contact[a])
    (u v : Cell → Fin 3 → ℝ) (w : Contact[a] → Fin 3 → ℝ)
    (hEdge : ∀ t k, u t k =
      ∑ d ∈ Finset.univ.filter (fun d : Contact[a] => d.val.1 = t), w d k)
    (ε dl : ℝ) (J : ∀ j, ActualOriginContactCuspJets (v (e j).val.1) (w (e j)) ε)
    (n : Fin (N + 1) → Fin 3 → Fin (s.numLeaves + 2))
    (d : Fin (N + 1) → Fin 3 → FreeGroup (LeafIndex s))
    (Y : ℝ → {y : Coordinates s // StrictAdmissible 0 s y})
    (T : ∀ t, ActualFiniteNormalizedRealization ⟨⟨s, (Y t).val⟩, (Y t).property⟩)
    (z : ℝ → Coordinates s)
    (hZ : ∀ᶠ t in 𝓝 0, z t = bcFiniteForestLogLambdaRatios s (Y t).val)
    (F : ℝ → SL(2, ℝ)) (c : FreeGroup (LeafIndex s)) (L : ℝ → ℝ)
    (hL : HasDerivAt L dl 0)
    (hPeriod : ∀ᶠ t in 𝓝 0, actualFiniteShapeAxialWord (z t) (F t) c = project (diagonal (L t))) :
    let P (j : Fin (N + 1)) (k : Fin 3) :=
      originKleinPole (actualFiniteShapeUnitCuspAxialRow R.val (n j k) (d j k) 1)
    (∀ j k, ∀ᶠ t in 𝓝 0, (J j).row k t =
      actualFiniteShapeUnitCuspAxialRow (T t).val (n j k) (d j k) (F t)) →
    (∀ (j : Fin N) (k : Fin 2), P j.castSucc (Exit k) = P j.succ ((J j.succ).entryCorners k)) →
    (∀ k : Fin 2,
      let g := R.val.cusps.lift.equivalence.symm (actualFiniteShapeWordEquiv x R.val c)
      P (Fin.last N) (Exit k) = kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (g : SL(2, ℝ)))
        (P 0 ((J 0).entryCorners k))) →
    ∑ t, actualOriginCyclicLogLambdaPair (u t) (v t) = -ε * dl := by
  intro P hRow hJoin hClose
  let b (j : Fin (N+1)) (k : Fin 3) :=
    d j k * actualFiniteShapePeripheralWord R.val (n j k) * (d j k)⁻¹
  let C (j : Fin (N+1)) (k : Fin 3) (t : ℝ) := actualFiniteShapeAxialWord (z t) (F t) (b j k)
  have hNorm (j : Fin (N+1)) (k : Fin 3) : ∀ᶠ t in 𝓝 0,
      project ((J j).row k t) * C j k t * (project ((J j).row k t))⁻¹ =
        project (unipotent 1) := by
    filter_upwards [hRow j k,hZ] with t ht hz
    rw [ht]
    change project (actualFiniteShapeUnitCuspAxialRow (T t).val (n j k) (d j k) (F t)) *
      actualFiniteShapeAxialWord (z t) (F t) (b j k) * _ = _
    rw [hz]
    exact actual_finite_shape_unit_cusp_axial_row_normalizes hx (Y t).property R (T t)
      (n j k) (d j k) (F t)
  have hSame (j : Fin N) (k : Fin 2) :
      b j.castSucc (Exit k) = b j.succ ((J j.succ).entryCorners k) :=
    actual_finite_shape_translated_words_eq_of_shared_cusp hx R _ _ _ _ (hJoin j k)
  have hLast (k : Fin 2) :
      b (Fin.last N) (Exit k) = c * b 0 ((J 0).entryCorners k) * c⁻¹ :=
    actual_finite_shape_translated_words_eq_of_period_cusp hx R _ _ c _ _ (hClose k)
  refine actual_origin_fn_cyclic_sum_eq_of_local_marked_period_peripherals S i a e u v w
    hEdge ε dl J
    (fun j k => C j.castSucc (Exit k)) (fun _ _ => 1) (fun _ _ => one_ne_zero)
    (fun j k => hNorm j.castSucc (Exit k)) ?_
    (fun k => C 0 ((J 0).entryCorners k)) (fun _ => 1) (fun _ => one_ne_zero) L hL
    (fun k => hNorm 0 ((J 0).entryCorners k)) ?_
  · intro j k
    have hEq (t : ℝ) : C j.castSucc (Exit k) t = C j.succ ((J j.succ).entryCorners k) t :=
      congrArg (actualFiniteShapeAxialWord (z t) (F t)) (hSame j k)
    filter_upwards [hNorm j.succ ((J j.succ).entryCorners k)] with t ht
    rw [hEq]
    exact ht
  · intro k
    filter_upwards [hNorm (Fin.last N) (Exit k),hPeriod] with t ht hp
    have hEq : C (Fin.last N) (Exit k) t =
        project (diagonal (L t)) * C 0 ((J 0).entryCorners k) t * (project (diagonal (L t)))⁻¹ := by
      change actualFiniteShapeAxialWord (z t) (F t) (b (Fin.last N) (Exit k)) = _
      rw [hLast,finite_shape_axial_word_conj,hp]
    rw [←hEq]
    exact ht

end WP.V5.Brownian.BC.FiniteForestGeometry
