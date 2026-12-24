import Papers.WP.Proof.Geometry.ActualGlobalTrialEnergy.ActualGlobalTrialEnergyBudget

/-! A genuine finite-energy extension from the literal trimmed quotient to
its SAME original caller. The actual quotient function and weak derivatives
are constructed internally; all original values on the trimmed interior are
retained. The global energy factor three counts the original outer strips once. -/

noncomputable section

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut

theorem actual_finite_energy_caller_extension (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))
    (z : ℍ) (hz : z ∈ cutOpen Gamma F) (b : ℝ)
    (hb : ∀ c ∈ F, Classes.length Gamma c < b) (hsmall : b ≤ (2 * Real.exp 1)⁻¹)
    (u : Space (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b) → ℂ)
    (hu : MemLp u 2 (canonicalArea (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b)))
    (gx gy : Plane → ℂ)
    (hw : WeakGradientOn (planeInterior (actualTrimmedPieceDomain Gamma F z b))
      (domainPlaneLift (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b)
        (actual_trimmed_piece_interior_nonempty Gamma F hs hd z hz b hb hsmall) u) gx gy)
    (hE : domainGradientEnergy (pieceGroup Gamma F z)
      (actualTrimmedPieceDomain Gamma F z b) gx gy < ⊤) :
    ∃ U : Space (pieceGroup Gamma F z) (pieceDomain Gamma F z) → ℂ,
      MemLp U 2 (canonicalArea (pieceGroup Gamma F z) (pieceDomain Gamma F z)) ∧
      ∃ Gx Gy : Plane → ℂ,
        WeakGradientOn (planeInterior (pieceDomain Gamma F z))
          (domainPlaneLift (pieceGroup Gamma F z) (pieceDomain Gamma F z)
            (pieceDomain_interior_nonempty Gamma F z hz) U) Gx Gy ∧
        EqOn (domainPlaneLift (pieceGroup Gamma F z) (pieceDomain Gamma F z)
          (pieceDomain_interior_nonempty Gamma F z hz) U)
          (domainPlaneLift (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b)
            (actual_trimmed_piece_interior_nonempty Gamma F hs hd z hz b hb hsmall) u)
          (planeInterior (actualTrimmedPieceDomain Gamma F z b)) ∧
        domainGradientEnergy (pieceGroup Gamma F z) (pieceDomain Gamma F z) Gx Gy ≤
          3 * domainGradientEnergy (pieceGroup Gamma F z)
            (actualTrimmedPieceDomain Gamma F z b) gx gy ∧
        domainGradientEnergy (pieceGroup Gamma F z) (pieceDomain Gamma F z) Gx Gy < ⊤ := by
  classical
  obtain ⟨lo, hi, v, dx, dy, U, Gx, Gy, hglobal, hLp, hAll, _, hEq, _, hPair⟩ :=
    actual_global_quotient_weak_trial Gamma F hs hd z hz b hb hsmall u hu gx gy hw hE
  let K := pieceGroup Gamma F z
  let B := ConnectedComponents (boundary K (pieceDomain Gamma F z))
  let ell := finiteCutBoundaryPeriod Gamma F hs hd z hz
  have hside (k : B) :
      (lo k = 0 ∧ hi k = physicalTrimmingRadius (ell k) b + 1) ∨
        (lo k = -(physicalTrimmingRadius (ell k) b + 1) ∧ hi k = 0) := by
    rcases (hAll k).2.1 with ⟨hlo, hhi, _⟩ | ⟨hlo, hhi, _⟩
    · exact Or.inl ⟨hlo, hhi⟩
    · exact Or.inr ⟨hlo, hhi⟩
  have hbound := actual_global_trial_energy_budget Gamma F hs hd z hz b hb hsmall
    u U gx gy Gx Gy hw hglobal hEq lo hi v dx dy (fun k => (hAll k).1) hside
    (fun k => (hAll k).2.2.1) (fun k => (hAll k).2.2.2.2.2.2) hPair
  exact ⟨U, hLp, Gx, Gy, hglobal, hEq, hbound,
    lt_of_le_of_lt hbound (ENNReal.mul_lt_top (by norm_num) hE)⟩

end WP.V5.Stage1.FermiCollar
