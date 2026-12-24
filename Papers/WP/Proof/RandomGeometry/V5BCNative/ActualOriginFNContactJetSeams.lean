import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNCompleteContactJetPeriod
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNCutCuspLambda

/-! Two consecutive physical contacts use the same normalized peripherals
on their shared side. Their two primitive values coincide in the common
axial frame, including when different normalized cusp lifts were chosen. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped MatrixGroups

namespace WP.V5.Brownian.BC

open WP.V5.RootedHolonomy.PositiveFrame (project)
open WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.AxisClassification (unipotent)

/-- Distinct normalized representatives of one original parabolic have
the same real cusp pole and absolute lower-row log scale. -/
theorem actual_origin_fn_axial_row_readouts_eq_of_normalized_peripheral
    (M N : SL(2, ℝ)) (d : PSL(2, ℝ)) (q : ℝ) (hq : q ≠ 0)
    (hM : project M * d * (project M)⁻¹ = project (unipotent q))
    (hN : project N * d * (project N)⁻¹ = project (unipotent q)) :
    actualOriginCuspRowPosition M = actualOriginCuspRowPosition N ∧
      actualOriginCuspRowLogScale M = actualOriginCuspRowLogScale N := by
  obtain ⟨s,hs,hRow⟩ := actual_origin_normalized_peripheral_row_unique M N d q hq hM hN
  unfold actualOriginCuspRowPosition actualOriginCuspRowLogScale
  rw [hRow 0,hRow 1]
  rcases hs with rfl | rfl
  · simp only [one_mul,and_self]
  · simp only [neg_one_mul,neg_div_neg_eq,abs_neg,and_self]

private theorem actual_origin_contact_cusp_jet_agrees
    {v w v' w' : Fin 3 → ℝ} {ε : ℝ}
    (J : ActualOriginContactCuspJets v w ε) (K : ActualOriginContactCuspJets v' w' ε)
    (a b : Fin 3) (d : ℝ → PSL(2, ℝ)) (q : ℝ) (hq : q ≠ 0)
    (hJ : ∀ t, project (J.row a t) * d t * (project (J.row a t))⁻¹ = project (unipotent q))
    (hK : ∀ t, project (K.row b t) * d t * (project (K.row b t))⁻¹ = project (unipotent q)) :
    J.pole a = K.pole b ∧ J.poleDerivative a = K.poleDerivative b ∧
      J.logScaleDerivative a = K.logScaleDerivative b := by
  have h (t : ℝ) := actual_origin_fn_axial_row_readouts_eq_of_normalized_peripheral
    (J.row a t) (K.row b t) (d t) q hq (hJ t) (hK t)
  have hPole := funext fun t => (h t).1
  have hScale := funext fun t => (h t).2
  have hDP := J.poleJet a
  have hDS := J.logScaleJet a
  rw [hPole] at hDP
  rw [hScale] at hDS
  exact ⟨(J.initialPole a).symm.trans ((h 0).1.trans (K.initialPole b)),
    hDP.unique (K.poleJet b), hDS.unique (K.logScaleJet b)⟩

/-- When both actual side frames read the same two normalized peripheral
curves, their primitive values agree. This identifies the neighboring
cusp-jet primitives without identifying the chosen SL representatives. -/
theorem actual_origin_fn_contact_primitive_eq_of_normalized_peripherals
    {v w v' w' : Fin 3 → ℝ} {ε : ℝ}
    (J : ActualOriginContactCuspJets v w ε) (K : ActualOriginContactCuspJets v' w' ε)
    (a b : Fin 2 → Fin 3) (d : Fin 2 → ℝ → PSL(2, ℝ)) (q : Fin 2 → ℝ) (hq : ∀ j, q j ≠ 0)
    (hJ : ∀ j t, project (J.row (a j) t) * d j t * (project (J.row (a j) t))⁻¹ =
      project (unipotent (q j)))
    (hK : ∀ j t, project (K.row (b j) t) * d j t * (project (K.row (b j) t))⁻¹ =
      project (unipotent (q j))) :
    J.primitive (a 0) (a 1) = K.primitive (b 0) (b 1) := by
  obtain ⟨hp₀,hx₀,hu₀⟩ := actual_origin_contact_cusp_jet_agrees J K (a 0) (b 0)
    (d 0) (q 0) (hq 0) (hJ 0) (hK 0)
  obtain ⟨hp₁,hx₁,hu₁⟩ := actual_origin_contact_cusp_jet_agrees J K (a 1) (b 1)
    (d 1) (q 1) (hq 1) (hJ 1) (hK 1)
  unfold ActualOriginContactCuspJets.primitive
  rw [hp₀,hp₁,hx₀,hx₁,hu₀,hu₁]

/-- Across a closing cuff period, the actual pair of marked normalized
peripherals is translated by the same varying physical diagonal period.
The primitive difference is exactly half its length derivative. -/
theorem actual_origin_fn_contact_primitive_add_of_period_peripherals
    {v w v' w' : Fin 3 → ℝ} {ε : ℝ}
    (J : ActualOriginContactCuspJets v w ε) (K : ActualOriginContactCuspJets v' w' ε)
    (a b : Fin 2 → Fin 3) (d : Fin 2 → ℝ → PSL(2, ℝ)) (q : Fin 2 → ℝ) (hq : ∀ j, q j ≠ 0)
    (L : ℝ → ℝ) (dl : ℝ) (hL : HasDerivAt L dl 0)
    (hJ : ∀ j t, project (J.row (a j) t) * d j t * (project (J.row (a j) t))⁻¹ =
      project (unipotent (q j)))
    (hK : ∀ j t, project (K.row (b j) t) *
      (project (diagonal (L t)) * d j t * (project (diagonal (L t)))⁻¹) *
        (project (K.row (b j) t))⁻¹ = project (unipotent (q j)))
    (hOrder : J.pole (a 0) < J.pole (a 1)) :
    K.primitive (b 0) (b 1) = J.primitive (a 0) (a 1) + dl / 2 := by
  let T (j : Fin 2) (t : ℝ) := J.row (a j) t * (diagonal (L t))⁻¹
  let δ (j : Fin 2) (t : ℝ) := project (diagonal (L t)) * d j t * (project (diagonal (L t)))⁻¹
  have hT (j : Fin 2) (t : ℝ) :
      project (T j t) * δ j t * (project (T j t))⁻¹ = project (unipotent (q j)) := by
    dsimp only [T,δ]
    simp only [project.map_mul,project.map_inv]
    calc
      _ = project (J.row (a j) t) * d j t * (project (J.row (a j) t))⁻¹ := by group
      _ = _ := hJ j t
  have hRow (j : Fin 2) (t : ℝ) :=
    actual_origin_fn_axial_row_readouts_eq_of_normalized_peripheral (K.row (b j) t)
      (T j t) (δ j t) (q j) (hq j) (hK j t) (hT j t)
  have hPole (j : Fin 2) : K.pole (b j) = actualOriginCuspRowPosition (T j 0) :=
    (K.initialPole (b j)).symm.trans (hRow j 0).1
  have hX' (j : Fin 2) :
      HasDerivAt (fun t => actualOriginCuspRowPosition (T j t)) (K.poleDerivative (b j)) 0 := by
    rw [←show (fun t => actualOriginCuspRowPosition (K.row (b j) t)) =
      (fun t => actualOriginCuspRowPosition (T j t)) from funext fun t => (hRow j t).1]
    exact K.poleJet (b j)
  have hU' (j : Fin 2) :
      HasDerivAt (fun t => actualOriginCuspRowLogScale (T j t)) (K.logScaleDerivative (b j)) 0 := by
    rw [←show (fun t => actualOriginCuspRowLogScale (K.row (b j) t)) =
      (fun t => actualOriginCuspRowLogScale (T j t)) from funext fun t => (hRow j t).2]
    exact K.logScaleJet (b j)
  have h := actual_origin_fn_period_primitive_of_endpoint_jets (J.row (a 0)) (J.row (a 1)) L
    (J.poleDerivative (a 0)) (J.poleDerivative (a 1))
    (J.logScaleDerivative (a 0)) (J.logScaleDerivative (a 1))
    (K.poleDerivative (b 0)) (K.poleDerivative (b 1))
    (K.logScaleDerivative (b 0)) (K.logScaleDerivative (b 1)) dl
    (J.finiteRow (a 0)) (J.finiteRow (a 1)) (J.poleJet (a 0)) (J.poleJet (a 1))
    (J.logScaleJet (a 0)) (J.logScaleJet (a 1)) hL (hX' 0) (hX' 1) (hU' 0) (hU' 1)
    (by simpa only [J.initialPole] using hOrder)
  simpa only [ActualOriginContactCuspJets.primitive,hPole,J.initialPole,T] using h

end WP.V5.Brownian.BC
