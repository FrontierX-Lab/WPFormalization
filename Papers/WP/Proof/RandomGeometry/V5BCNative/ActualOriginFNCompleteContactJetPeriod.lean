import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNContactContraction
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNCompleteStripContraction

/-! The full physical cuff contraction uses the actual local cusp-row
readouts in the order of the original quotient wall contacts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Brownian.BC

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource

/-- Actual cusp row data read in the axial frame of a crossed tile.
The rotation puts its three physically consecutive real poles in order. -/
structure ActualOriginContactCuspJets (variation turn : Fin 3 → ℝ) (ε : ℝ) where
  rotation : Fin 3
  row : Fin 3 → ℝ → SL(2, ℝ)
  pole : Fin 3 → ℝ
  poleDerivative : Fin 3 → ℝ
  logScaleDerivative : Fin 3 → ℝ
  finiteRow : ∀ j t, row j t 1 0 ≠ 0
  distinctPole : ∀ a b : Fin 3, a ≠ b → ∀ t,
    actualOriginCuspRowPosition (row a t) ≠ actualOriginCuspRowPosition (row b t)
  initialPole : ∀ j, actualOriginCuspRowPosition (row j 0) = pole j
  poleJet : ∀ j, HasDerivAt (fun t => actualOriginCuspRowPosition (row j t)) (poleDerivative j) 0
  logScaleJet : ∀ j, HasDerivAt (fun t => actualOriginCuspRowLogScale (row j t))
    (logScaleDerivative j) 0
  lambdaJet : ∀ j, HasDerivAt (fun t =>
    Real.log (actualOriginPhysicalLambda (row j t) (row (j + 1) t))) (variation (j + rotation)) 0
  twistReadout : ∀ j, turn (j + rotation) =
    actualOriginCoorientedCrossingRate ε (pole j) (pole (j + 1))
  firstLess : pole 0 < pole 1
  lastGreater : pole 1 < pole 2
  firstNegative : pole 0 < 0
  middleNonzero : pole 1 ≠ 0
  lastPositive : 0 < pole 2

namespace ActualOriginContactCuspJets

variable {variation turn : Fin 3 → ℝ} {ε : ℝ} (J : ActualOriginContactCuspJets variation turn ε)

def primitive (a b : Fin 3) : ℝ :=
  actualOriginTwistStripPrimitive (J.pole a) (J.pole b)
    (J.poleDerivative a) (J.poleDerivative b) (J.logScaleDerivative a) (J.logScaleDerivative b)

/-- The incoming physical side is selected by the sign of the middle pole. -/
def entry : ℝ := if 0 < J.pole 1 then J.primitive 0 1 else J.primitive 1 2

/-- The outgoing physical side joins the two extreme ideal poles. -/
def exit : ℝ := J.primitive 0 2

end ActualOriginContactCuspJets

/-- Rotating a literal tile's side numbering to its finite axial poles
reads the same cyclic pairing, including its cooriented primitive difference. -/
theorem actual_origin_fn_contact_cusp_jet_primitive {v w : Fin 3 → ℝ} {ε : ℝ}
    (J : ActualOriginContactCuspJets v w ε) :
    actualOriginCyclicLogLambdaPair w v = ε * (2 * (J.entry - J.exit)) := by
  rw [←actual_origin_cyclic_log_lambda_pair_rotate w v J.rotation]
  obtain ⟨hPos,hNeg⟩ := actual_origin_fn_contact_contraction_of_axial_jets J.row J.pole
    J.poleDerivative J.logScaleDerivative
    (fun j => v (j + J.rotation)) (fun j => w (j + J.rotation)) ε
    J.finiteRow J.distinctPole J.initialPole J.poleJet J.logScaleJet J.lambdaJet J.twistReadout
    J.firstLess J.lastGreater J.firstNegative J.lastPositive
  rcases lt_or_gt_of_ne J.middleNonzero with h | h
  · simpa only [ActualOriginContactCuspJets.entry,ActualOriginContactCuspJets.exit,
      ActualOriginContactCuspJets.primitive,ite_eq_right h.not_gt] using hNeg h
  · simpa only [ActualOriginContactCuspJets.entry,ActualOriginContactCuspJets.exit,
      ActualOriginContactCuspJets.primitive,ite_eq_left h] using hPos h

variable {Δ : SurfaceGroup} {n : ℕ} (S : LabelledCuspGeometry Δ n) (i : Fin n)

local notation "Cell" => ActualOriginQuotientFanCell S i
local notation "Contact[" a "]" => ActualOriginAxialBaseWallContacts S i a

/-- The original quotient-tile sum contracts with the physical cuff by
exactly its length differential. The local hypotheses are the actual
cusp-row jets and their matching at successive sides and at the closing
deck pairing. The local contraction identities are derived from those jets. -/
theorem actual_origin_fn_cyclic_sum_eq_of_contact_cusp_jet_period
    (a : PSLAxis Δ) [Fintype Cell] [DecidableEq Cell] [Fintype Contact[a]]
    {N : ℕ} (e : Fin (N + 1) ≃ Contact[a])
    (u v : Cell → Fin 3 → ℝ) (w : Contact[a] → Fin 3 → ℝ)
    (hEdge : ∀ t k, u t k =
      ∑ c ∈ Finset.univ.filter (fun c : Contact[a] => c.val.1 = t), w c k)
    (ε dl : ℝ) (J : ∀ j, ActualOriginContactCuspJets (v (e j).val.1) (w (e j)) ε)
    (hJoin : ∀ j : Fin N, (J j.castSucc).exit = (J j.succ).entry)
    (hPeriod : (J (Fin.last N)).exit = (J 0).entry + dl / 2) :
    ∑ t, actualOriginCyclicLogLambdaPair (u t) (v t) = -ε * dl := by
  let P (k : ℕ) := if hk : k < N + 1 then (J ⟨k,hk⟩).entry else (J (Fin.last N)).exit
  apply actual_origin_fn_cyclic_sum_eq_of_complete_physical_strip S i a e u v w hEdge P dl ε
  · simpa [P] using hPeriod
  · intro j
    rw [actual_origin_fn_contact_cusp_jet_primitive (J j)]
    have hEntry : P j.val = (J j).entry := dite_eq_left j.isLt
    have hExit : P (j.val + 1) = (J j).exit := by
      by_cases hj : j.val < N
      · let k : Fin N := ⟨j.val,hj⟩
        have hLt : j.val + 1 < N + 1 := Nat.succ_lt_succ hj
        rw [show P (j.val + 1) = (J k.succ).entry from dite_eq_left hLt,←hJoin k]
        rfl
      · have hVal : j.val = N := by
          have h := j.isLt
          omega
        have hEq : j = Fin.last N := Fin.ext hVal
        subst j
        dsimp only [P]
        exact dite_eq_right (by simp)
    rw [hEntry,hExit]

end WP.V5.Brownian.BC
