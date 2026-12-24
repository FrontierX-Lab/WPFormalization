import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNMarkedPeriodContraction
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNMovingFrameRowJets

/-! The physical cuff contraction only uses the germ of the changing
strict shape, so the exact contact data need hold in a neighborhood. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Filter
open scoped Topology MatrixGroups UpperHalfPlane

namespace WP.V5.Brownian.BC

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.RootedHolonomy.PositiveFrame (project)
open WP.Geometry.HyperbolicModel.Axial (diagonal)
open WP.Geometry.HyperbolicModel.Axial.AxisClassification (unipotent)

private def localParameter (P : ℝ → Prop) (t : ℝ) : ℝ := by
  classical exact if P t then t else 0

private theorem local_parameter_zero (P : ℝ → Prop) : localParameter P 0 = 0 := by
  simp [localParameter]

private theorem local_parameter_valid (P : ℝ → Prop) (hP : ∀ᶠ t in 𝓝 0, P t) (t : ℝ) :
    P (localParameter P t) := by
  classical
  by_cases h : P t
  · rwa [localParameter,ite_eq_left h]
  · simpa only [localParameter,ite_eq_right h] using hP.self_of_nhds

private theorem local_parameter_eventuallyEq (P : ℝ → Prop) (hP : ∀ᶠ t in 𝓝 0, P t) :
    localParameter P =ᶠ[𝓝 0] id := by
  classical
  filter_upwards [hP] with t ht
  simp [localParameter,ht]

/-- The exact axial cusp rows and their derivative germs furnish the contact
jet whenever the base crossed tile has the physical finite pole order. -/
theorem actual_origin_fn_exists_contact_cusp_jets_of_local_rows
    (v w : Fin 3 → ℝ) (ε : ℝ) (rotation : Fin 3) (A : Fin 3 → ℝ → SL(2, ℝ))
    (dx du : Fin 3 → ℝ)
    (hFinite : ∀ j, ∀ᶠ t in 𝓝 0, A j t 1 0 ≠ 0)
    (hPole : ∀ j, HasDerivAt (fun t => actualOriginCuspRowPosition (A j t)) (dx j) 0)
    (hScale : ∀ j, HasDerivAt (fun t => actualOriginCuspRowLogScale (A j t)) (du j) 0)
    (hVariation : ∀ j, HasDerivAt (fun t =>
      Real.log (actualOriginPhysicalLambda (A j t) (A (j + 1) t))) (v (j + rotation)) 0)
    (hTurn : ∀ j, w (j + rotation) = actualOriginCoorientedCrossingRate ε
      (actualOriginCuspRowPosition (A j 0)) (actualOriginCuspRowPosition (A (j + 1) 0)))
    (h01 : actualOriginCuspRowPosition (A 0 0) < actualOriginCuspRowPosition (A 1 0))
    (h12 : actualOriginCuspRowPosition (A 1 0) < actualOriginCuspRowPosition (A 2 0))
    (hNeg : actualOriginCuspRowPosition (A 0 0) < 0)
    (hMiddle : actualOriginCuspRowPosition (A 1 0) ≠ 0)
    (hPos : 0 < actualOriginCuspRowPosition (A 2 0)) :
    ∃ J : ActualOriginContactCuspJets v w ε,
      J.rotation = rotation ∧ (∀ j, J.pole j = actualOriginCuspRowPosition (A j 0)) ∧
      ∀ᶠ t in 𝓝 0, ∀ j, J.row j t = A j t := by
  let X (j : Fin 3) (t : ℝ) := actualOriginCuspRowPosition (A j t)
  let P (t : ℝ) := (∀ j, A j t 1 0 ≠ 0) ∧ X 0 t < X 1 t ∧ X 1 t < X 2 t
  have hP : ∀ᶠ t in 𝓝 0, P t := by
    have hA := eventually_all.mpr hFinite
    have hB := (hPole 0).continuousAt.eventually_lt (hPole 1).continuousAt h01
    have hC := (hPole 1).continuousAt.eventually_lt (hPole 2).continuousAt h12
    exact hA.and (hB.and hC)
  let θ := localParameter P
  have hθ₀ : θ 0 = 0 := local_parameter_zero P
  have hθ : θ =ᶠ[𝓝 0] id := local_parameter_eventuallyEq P hP
  have hValid (t : ℝ) : P (θ t) := local_parameter_valid P hP t
  let J : ActualOriginContactCuspJets v w ε :=
    { rotation := rotation
      row := fun j t => A j (θ t)
      pole := fun j => X j 0
      poleDerivative := dx
      logScaleDerivative := du
      finiteRow := fun j t => (hValid t).1 j
      distinctPole := by
        intro a b hab t
        have h0 := (hValid t).2.1
        have h1 := (hValid t).2.2
        have h2 := h0.trans h1
        fin_cases a <;> fin_cases b
        · exact (hab rfl).elim
        · exact h0.ne
        · exact h2.ne
        · exact h0.ne.symm
        · exact (hab rfl).elim
        · exact h1.ne
        · exact h2.ne.symm
        · exact h1.ne.symm
        · exact (hab rfl).elim
      initialPole := fun j => congrArg (X j) hθ₀
      poleJet := fun j => (hPole j).congr_of_eventuallyEq (hθ.mono fun _ ht => congrArg (X j) ht)
      logScaleJet := fun j => (hScale j).congr_of_eventuallyEq
        (hθ.mono fun _ ht => congrArg (fun u => actualOriginCuspRowLogScale (A j u)) ht)
      lambdaJet := fun j => (hVariation j).congr_of_eventuallyEq
        (hθ.mono fun _ ht => congrArg
          (fun u => Real.log (actualOriginPhysicalLambda (A j u) (A (j + 1) u))) ht)
      twistReadout := hTurn
      firstLess := h01
      lastGreater := h12
      firstNegative := hNeg
      middleNonzero := hMiddle
      lastPositive := hPos }
  refine ⟨J,rfl,fun _ => rfl,?_⟩
  filter_upwards [hθ] with t ht j
  change A j (θ t) = A j t
  exact congrArg (A j) ht

private def ActualOriginContactCuspJets.reparam {v w : Fin 3 → ℝ} {ε : ℝ}
    (J : ActualOriginContactCuspJets v w ε) (P : ℝ → Prop) (hP : ∀ᶠ t in 𝓝 0, P t) :
    ActualOriginContactCuspJets v w ε :=
  let θ := localParameter P
  let hθ : θ =ᶠ[𝓝 0] id := local_parameter_eventuallyEq P hP
  { J with
    row := fun j t => J.row j (θ t)
    finiteRow := fun j t => J.finiteRow j (θ t)
    distinctPole := fun a b h t => J.distinctPole a b h (θ t)
    initialPole := fun j =>
      (congrArg (fun t => actualOriginCuspRowPosition (J.row j t))
        (local_parameter_zero P)).trans (J.initialPole j)
    poleJet := fun j => (J.poleJet j).congr_of_eventuallyEq
      (hθ.mono fun _ ht => congrArg (fun u => actualOriginCuspRowPosition (J.row j u)) ht)
    logScaleJet := fun j => (J.logScaleJet j).congr_of_eventuallyEq
      (hθ.mono fun _ ht => congrArg (fun u => actualOriginCuspRowLogScale (J.row j u)) ht)
    lambdaJet := fun j => (J.lambdaJet j).congr_of_eventuallyEq
      (hθ.mono fun _ ht => congrArg
        (fun u => Real.log (actualOriginPhysicalLambda (J.row j u) (J.row (j + 1) u))) ht) }

variable {Δ : SurfaceGroup} {n : ℕ} (S : LabelledCuspGeometry Δ n) (i : Fin n)

local notation "Cell" => ActualOriginQuotientFanCell S i
local notation "Contact[" a "]" => ActualOriginAxialBaseWallContacts S i a

/-- The actual cuff strip contracts by its physical length derivative when
its shared primitive words and its closing period agree locally. -/
theorem actual_origin_fn_cyclic_sum_eq_of_local_marked_period_peripherals
    (a : PSLAxis Δ) [Fintype Cell] [DecidableEq Cell] [Fintype Contact[a]]
    {N : ℕ} (e : Fin (N + 1) ≃ Contact[a])
    (u v : Cell → Fin 3 → ℝ) (w : Contact[a] → Fin 3 → ℝ)
    (hEdge : ∀ t k, u t k =
      ∑ c ∈ Finset.univ.filter (fun c : Contact[a] => c.val.1 = t), w c k)
    (ε dl : ℝ) (J : ∀ j, ActualOriginContactCuspJets (v (e j).val.1) (w (e j)) ε)
    (p : Fin N → Fin 2 → ℝ → PSL(2, ℝ)) (q : Fin N → Fin 2 → ℝ)
    (hq : ∀ j k, q j k ≠ 0)
    (hExit : ∀ j k, ∀ᶠ t in 𝓝 0,
      project ((J j.castSucc).row (ActualOriginContactCuspJets.exitCorners k) t) *
        p j k t * (project ((J j.castSucc).row (ActualOriginContactCuspJets.exitCorners k) t))⁻¹ =
          project (unipotent (q j k)))
    (hEntry : ∀ j k, ∀ᶠ t in 𝓝 0,
      project ((J j.succ).row ((J j.succ).entryCorners k) t) * p j k t *
        (project ((J j.succ).row ((J j.succ).entryCorners k) t))⁻¹ =
          project (unipotent (q j k)))
    (r : Fin 2 → ℝ → PSL(2, ℝ)) (s : Fin 2 → ℝ) (hs : ∀ k, s k ≠ 0)
    (L : ℝ → ℝ) (hL : HasDerivAt L dl 0)
    (hInitial : ∀ k, ∀ᶠ t in 𝓝 0,
      project ((J 0).row ((J 0).entryCorners k) t) * r k t *
        (project ((J 0).row ((J 0).entryCorners k) t))⁻¹ = project (unipotent (s k)))
    (hTerminal : ∀ k, ∀ᶠ t in 𝓝 0,
      project ((J (Fin.last N)).row (ActualOriginContactCuspJets.exitCorners k) t) *
        (project (diagonal (L t)) * r k t * (project (diagonal (L t)))⁻¹) *
          (project ((J (Fin.last N)).row (ActualOriginContactCuspJets.exitCorners k) t))⁻¹ =
            project (unipotent (s k))) :
    ∑ t, actualOriginCyclicLogLambdaPair (u t) (v t) = -ε * dl := by
  have hX := eventually_all.mpr (fun j => eventually_all.mpr (hExit j))
  have hE := eventually_all.mpr (fun j => eventually_all.mpr (hEntry j))
  have hI := eventually_all.mpr hInitial
  have hT := eventually_all.mpr hTerminal
  let H : {P : ℝ → Prop // ∀ᶠ t in 𝓝 0, P t} := ⟨_,hX.and (hE.and (hI.and hT))⟩
  let P := H.val
  have hP : ∀ᶠ t in 𝓝 0, P t := H.property
  let θ := localParameter P
  let K (j : Fin (N+1)) := (J j).reparam P hP
  have hθ (t : ℝ) := local_parameter_valid P hP t
  have hD : HasDerivAt (fun t => L (θ t)) dl 0 :=
    hL.congr_of_eventuallyEq ((local_parameter_eventuallyEq P hP).mono (fun _ ht => congrArg L ht))
  exact actual_origin_fn_cyclic_sum_eq_of_marked_period_peripherals S i a e u v w hEdge ε dl K
    (fun j k t => p j k (θ t)) q hq (fun j k t => (hθ t).1 j k)
    (fun j k t => (hθ t).2.1 j k) (fun k t => r k (θ t)) s hs _ hD
    (fun k t => (hθ t).2.2.1 k) (fun k t => (hθ t).2.2.2 k)

end WP.V5.Brownian.BC
