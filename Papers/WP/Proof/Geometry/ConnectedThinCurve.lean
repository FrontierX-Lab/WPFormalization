import Papers.WP.Proof.Geometry.DeckCentralizer

noncomputable section
open scoped MatrixGroups UpperHalfPlane Topology
open Set Filter

namespace WP.Geometry.HyperbolicThin
open HyperbolicMargulis

/-- Along any actual continuous curve contained in the thin lift, all
nontrivial small movers belong to the same commuting class. Connectedness,
continuity and the proved half-unit Margulis lemma provide the global step. -/
theorem commute_along_connected_thin_curve
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (F : C(X, ℍ))
    (hthin : ∀ x, ∃ a : Γ, a ≠ 1 ∧ dist (F x) ((a : SL(2, ℝ)) • F x) < 1/2)
    (s t : X) (a b : Γ) (ha : a ≠ 1) (hb : b ≠ 1)
    (has : dist (F s) ((a : SL(2, ℝ)) • F s) < 1/2)
    (hbt : dist (F t) ((b : SL(2, ℝ)) • F t) < 1/2) : Commute a b := by
  let S := nontrivialDeckCommuteSetoid Γ
  let q (x : X) : {a : Γ // a ≠ 1} := ⟨(hthin x).choose, (hthin x).choose_spec.1⟩
  have hq (x : X) : dist (F x) (((q x).val : SL(2, ℝ)) • F x) < 1/2 :=
    (hthin x).choose_spec.2
  let f (x : X) : Quotient S := Quotient.mk S (q x)
  have hf : IsLocallyConstant f := by
    apply (IsLocallyConstant.iff_exists_open f).mpr
    intro x
    let U : Set X := {y | dist (F y) (((q x).val : SL(2, ℝ)) • F y) < 1/2}
    have hU : IsOpen U := isOpen_lt
      (F.continuous.dist ((isometry_smul ℍ ((q x).val : SL(2, ℝ))).continuous.comp F.continuous))
      continuous_const
    refine ⟨U, hU, hq x, ?_⟩
    intro y hy
    apply Quotient.sound
    exact deck_commute_of_small_displacement Γ (q y).val (q x).val (F y) (hq y) hy
  have has' : (Quotient.mk S ⟨a,ha⟩) = f s := Quotient.sound
    (deck_commute_of_small_displacement Γ a (q s).val (F s) has (hq s))
  have hbt' : (Quotient.mk S ⟨b,hb⟩) = f t := Quotient.sound
    (deck_commute_of_small_displacement Γ b (q t).val (F t) hbt (hq t))
  exact Quotient.exact (has'.trans ((hf.apply_eq_of_preconnectedSpace s t).trans hbt'.symm))

/-- A periodic actual thin curve makes any small mover commute with its
conjugate by the true period deck transformation. -/
theorem commute_with_period_conjugate_of_thin_curve
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (F : C(ℝ, ℍ)) (g : Γ) (P : ℝ)
    (hperiod : ∀ t, F (t+P) = (g : SL(2, ℝ)) • F t)
    (hthin : ∀ t, ∃ a : Γ, a ≠ 1 ∧ dist (F t) ((a : SL(2, ℝ)) • F t) < 1/2)
    (a : Γ) (ha : a ≠ 1) (hsmall : dist (F 0) ((a : SL(2, ℝ)) • F 0) < 1/2) :
    Commute a (g*a*g⁻¹) := by
  have hne : g*a*g⁻¹ ≠ 1 := by
    intro h
    apply ha
    have he := congrArg (fun b : Γ => g⁻¹*b*g) h
    convert he using 1 <;> group
  have hp : F P=(g : SL(2, ℝ)) • F 0 := by simpa using hperiod 0
  have hs : dist (F P) (((g*a*g⁻¹ : Γ) : SL(2, ℝ)) • F P) < 1/2 := by
    rw [hp]
    change dist ((g : SL(2, ℝ)) • F 0)
      (((g : SL(2, ℝ)) * (a : SL(2, ℝ)) * (g : SL(2, ℝ))⁻¹) • ((g : SL(2, ℝ)) • F 0)) < _
    simpa only [mul_smul, inv_smul_smul, (isometry_smul ℍ (g : SL(2, ℝ))).dist_eq] using hsmall
  exact commute_along_connected_thin_curve Γ F hthin 0 P a (g*a*g⁻¹) ha hne hsmall hs

end WP.Geometry.HyperbolicThin
