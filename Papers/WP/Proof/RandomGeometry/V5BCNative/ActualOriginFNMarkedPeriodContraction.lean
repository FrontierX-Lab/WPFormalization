import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNContactJetSeams

/-! A physical marked strip contracts by the cuff-length derivative
when its neighboring cusp jets read the genuine common peripherals. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Brownian.BC

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.RootedHolonomy.PositiveFrame (project)
open WP.Geometry.HyperbolicModel.Axial (diagonal)
open WP.Geometry.HyperbolicModel.Axial.AxisClassification (unipotent)

namespace ActualOriginContactCuspJets

variable {variation turn : Fin 3 → ℝ} {ε : ℝ} (J : ActualOriginContactCuspJets variation turn ε)

/-- The two ascending corners of the incoming side crossed by the cuff. -/
def entryCorners : Fin 2 → Fin 3 :=
  if 0 < J.pole 1 then ![0, 1] else ![1, 2]

/-- The two ascending corners of the outgoing side crossed by the cuff. -/
def exitCorners : Fin 2 → Fin 3 := ![0, 2]

theorem primitive_entryCorners :
    J.primitive (J.entryCorners 0) (J.entryCorners 1) = J.entry := by
  by_cases h : 0 < J.pole 1
  · simp [entryCorners,entry,h]
  · simp [entryCorners,entry,h]

theorem primitive_exitCorners :
    J.primitive (exitCorners 0) (exitCorners 1) = J.exit := rfl

theorem entryCorners_lt : J.pole (J.entryCorners 0) < J.pole (J.entryCorners 1) := by
  by_cases h : 0 < J.pole 1
  · simpa [entryCorners,h] using J.firstLess
  · simpa [entryCorners,h] using J.lastGreater

end ActualOriginContactCuspJets

variable {Δ : SurfaceGroup} {n : ℕ} (S : LabelledCuspGeometry Δ n) (i : Fin n)

local notation "Cell" => ActualOriginQuotientFanCell S i
local notation "Contact[" a "]" => ActualOriginAxialBaseWallContacts S i a

/-- For a marked cuff strip with actual axial cusp jets, common sides
are recorded by their normalized peripheral holonomies in the same frame.
The outermost side uses the diagonal conjugation by the actual cuff period.
These geometric identifications suffice for the exact physical pairing. -/
theorem actual_origin_fn_cyclic_sum_eq_of_marked_period_peripherals
    (a : PSLAxis Δ) [Fintype Cell] [DecidableEq Cell] [Fintype Contact[a]]
    {N : ℕ} (e : Fin (N + 1) ≃ Contact[a])
    (u v : Cell → Fin 3 → ℝ) (w : Contact[a] → Fin 3 → ℝ)
    (hEdge : ∀ t k, u t k =
      ∑ c ∈ Finset.univ.filter (fun c : Contact[a] => c.val.1 = t), w c k)
    (ε dl : ℝ) (J : ∀ j, ActualOriginContactCuspJets (v (e j).val.1) (w (e j)) ε)
    (p : Fin N → Fin 2 → ℝ → PSL(2, ℝ)) (q : Fin N → Fin 2 → ℝ)
    (hq : ∀ j k, q j k ≠ 0)
    (hExit : ∀ j k t, project ((J j.castSucc).row (ActualOriginContactCuspJets.exitCorners k) t) *
      p j k t * (project ((J j.castSucc).row (ActualOriginContactCuspJets.exitCorners k) t))⁻¹ =
        project (unipotent (q j k)))
    (hEntry : ∀ j k t, project ((J j.succ).row ((J j.succ).entryCorners k) t) *
      p j k t * (project ((J j.succ).row ((J j.succ).entryCorners k) t))⁻¹ =
        project (unipotent (q j k)))
    (r : Fin 2 → ℝ → PSL(2, ℝ)) (s : Fin 2 → ℝ) (hs : ∀ k, s k ≠ 0)
    (L : ℝ → ℝ) (hL : HasDerivAt L dl 0)
    (hInitial : ∀ k t, project ((J 0).row ((J 0).entryCorners k) t) * r k t *
      (project ((J 0).row ((J 0).entryCorners k) t))⁻¹ = project (unipotent (s k)))
    (hTerminal : ∀ k t,
      project ((J (Fin.last N)).row (ActualOriginContactCuspJets.exitCorners k) t) *
      (project (diagonal (L t)) * r k t * (project (diagonal (L t)))⁻¹) *
        (project ((J (Fin.last N)).row (ActualOriginContactCuspJets.exitCorners k) t))⁻¹ =
          project (unipotent (s k))) :
    ∑ t, actualOriginCyclicLogLambdaPair (u t) (v t) = -ε * dl := by
  apply actual_origin_fn_cyclic_sum_eq_of_contact_cusp_jet_period S i a e u v w hEdge ε dl J
  · intro j
    simpa only [(J j.castSucc).primitive_exitCorners,(J j.succ).primitive_entryCorners] using
      actual_origin_fn_contact_primitive_eq_of_normalized_peripherals (J j.castSucc) (J j.succ)
        ActualOriginContactCuspJets.exitCorners (J j.succ).entryCorners (p j) (q j) (hq j)
        (hExit j) (hEntry j)
  · simpa only [(J (Fin.last N)).primitive_exitCorners,(J 0).primitive_entryCorners] using
      actual_origin_fn_contact_primitive_add_of_period_peripherals (J 0) (J (Fin.last N))
        (J 0).entryCorners ActualOriginContactCuspJets.exitCorners r s hs L dl hL hInitial hTerminal
        (J 0).entryCorners_lt

end WP.V5.Brownian.BC
