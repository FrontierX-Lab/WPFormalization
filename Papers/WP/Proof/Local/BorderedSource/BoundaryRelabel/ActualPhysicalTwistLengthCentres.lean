import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualTraceExponentialMinima
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.BorderedFourHoledLengthFibre

/-! The exact original axial trace profiles give strict centers of the
actual physical length, measured in the existing real twist time. -/

noncomputable section
set_option autoImplicit false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BorderedSource WP.V5.Local.BasedCarrier WP.V5.Local.Statements

private theorem twice_arcosh_half_trace_lt {a b : ℝ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (h : a < b) : 2 * Real.arcosh (a / 2) < 2 * Real.arcosh (b / 2) :=
  mul_lt_mul_of_pos_left
    ((Real.arcosh_lt_arcosh (by linarith only [ha]) (by linarith only [hb])).mpr
      (div_lt_div_of_pos_right h (by norm_num))) (by norm_num)

/-- The physical length extracted from an actual twice-crossing trace is
strict on both sides of the same center. -/
theorem physical_length_strict_centre_of_two_crossing_profile (f : ℝ → ℝ) (a b c : ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hTrace : ∀ t, 2 < |a * Real.exp t + b * Real.exp (-t) + c|)
    (hF : ∀ t, f t = 2 * Real.arcosh (|a * Real.exp t + b * Real.exp (-t) + c| / 2)) :
    ∃ t, StrictAntiOn f (Iic t) ∧ StrictMonoOn f (Ici t) := by
  obtain ⟨u,hAnti,hMono⟩ := abs_trace_two_exponentials_has_strict_centre a b c ha hb
    (fun t h => by
      have ht := hTrace t
      norm_num [h] at ht)
  refine ⟨u,?_,?_⟩
  · intro x hx y hy hxy
    rw [hF,hF]
    exact twice_arcosh_half_trace_lt (hTrace y).le (hTrace x).le (hAnti hx hy hxy)
  · intro x hx y hy hxy
    rw [hF,hF]
    exact twice_arcosh_half_trace_lt (hTrace x).le (hTrace y).le (hMono hx hy hxy)

/-- A genuine one-crossing axial word uses half the physical twist time in
its trace. Convert its strict center back to the original full time. -/
theorem physical_length_strict_centre_of_one_crossing_profile (f : ℝ → ℝ) (a b : ℝ)
    (hTrace : ∀ t : ℝ, 2 ≤ |a * Real.exp (t / 2) + b * Real.exp (-(t / 2))|)
    (hF : ∀ t : ℝ, f t = 2 * Real.arcosh (|a * Real.exp (t / 2) + b * Real.exp (-(t / 2))| / 2)) :
    ∃ t, StrictAntiOn f (Iic t) ∧ StrictMonoOn f (Ici t) := by
  have hUnit (u : ℝ) : 2 ≤ |a * Real.exp u + b * Real.exp (-u)| := by
    simpa only [mul_div_cancel_left₀ u (show (2 : ℝ) ≠ 0 by norm_num)] using hTrace (2*u)
  obtain ⟨u,hAnti,hMono⟩ := abs_trace_one_crossing_has_strict_centre a b hUnit
  refine ⟨2*u,?_,?_⟩
  · intro x hx y hy hxy
    rw [hF,hF]
    exact twice_arcosh_half_trace_lt (hTrace y) (hTrace x)
      (hAnti (by change x / 2 ≤ u; linarith [mem_Iic.mp hx])
        (by change y / 2 ≤ u; linarith [mem_Iic.mp hy]) (by linarith))
  · intro x hx y hy hxy
    rw [hF,hF]
    exact twice_arcosh_half_trace_lt (hTrace x) (hTrace y)
      (hMono (by change u ≤ x / 2; linarith [mem_Ici.mp hx])
        (by change u ≤ y / 2; linarith [mem_Ici.mp hy]) (by linarith))

/-- On an actual four-holed cuff whose opposite curve is the given original
side product, the actual physical deformation has one strict length center. -/
theorem actual_bordered_twice_crossing_length_strict_centre
    {R : CofiniteSurfaceGroup} {n g : ℕ} {P₀ : PeripheralSystem R.val n} {L : Fin n → ℝ}
    (D : ReferencePants R P₀ g) (i : Fin (pantsDimension g n))
    (ρ : BorderedWP.MarkedRepresentation P₀ L) (τ : ℝ → BorderedWP.MarkedRepresentation P₀ L)
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (P : SL(2, ℝ)) (hP : NormalizesImageAxis ρ.val (D.axis i).deck P)
    (hTw : ∀ t, BorderedWP.PhysicalTwistRelation D i ρ (τ t) t)
    (b : PSLAxis R.val) (y z : Deck R.val) (hyz : y * z = b.deck)
    (hy : y ∈ componentStabilizer (D.axis i) (D.sides i).left)
    (hz : z ∈ componentStabilizer (D.axis i) (D.sides i).right)
    (hY : ¬ Commute (D.axis i).deck y) (hZ : ¬ Commute (D.axis i).deck z) :
    ∃ t, StrictAntiOn (fun s => physicalLength ((τ s).val.hom b.deck)) (Iic t) ∧
      StrictMonoOn (fun s => physicalLength ((τ s).val.hom b.deck)) (Ici t) := by
  obtain ⟨a,b',c,ha,hb,hTrace,hF⟩ := actual_bordered_twice_crossing_length_exponential_profile
    D i ρ τ l P hP hTw b y z hyz hy hz hY hZ
  exact physical_length_strict_centre_of_two_crossing_profile _ a b' c ha hb hTrace hF

end WP.V5.BoundaryRelabelProposal
