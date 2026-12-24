import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeGateGrid

/-! Two gates contradict a remote failure at the rounded deterministic grid site. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
open FiniteLabelledContour

open Boltzmann.Width.Flux
variable (n : ℕ) (y : Input n)

local notation "C" => originalPlaneLabelledTreeContour (Nat.succ_pos n) (Prod.fst (Sigma.fst y))

theorem emulation (A : ℝ) (k j B i : ℕ) (h : remoteFailure A k j B i n y) (z : ℤ) (s : ℕ)
    (hs : ∀ l ∈ Finset.Icc i (i + 2), |z + (atDepth (rootSteps n y) j l : ℤ)| < s)
    (hb : (B : ℝ) + 2 ≤ stride (rootSteps n y) j)
    (hG : ∀ right : Bool, ∃ (r : ℕ) (top : ℤ), s + 2 ≤ r ∧
      ((C).contour.pointedLabel y.2.1 < z - 8 * r ∨ top < (C).contour.pointedLabel y.2.1) ∧
      Gate (C).contour (2 * (n + 1)) right z s r B top) : False := by
  classical
  obtain ⟨_, _, _, γ, hγ, hi⟩ := h
  obtain ⟨hu, he⟩ := Finset.mem_filter.mp hi
  have hi' := cover_index_bound (by positivity : 0 < 2 ^ (j - k)) (Finset.mem_Ico.mp hu).2
  have h₁ := hγ.1 (atDepth (rootSteps n y) j (i + 2)) (gate_grid_before hb hi')
  have h₂ := hγ.1 (atDepth (rootSteps n y) j (i + 1)) (gate_grid_before hb (by omega))
  have h₃ := hγ.1 (atDepth (rootSteps n y) j i) (gate_grid_before hb (by omega))
  have h₄ := abs_lt.mp (hs (i + 2) (Finset.mem_Icc.mpr (by omega)))
  have h₅ := abs_lt.mp (hs i (Finset.mem_Icc.mpr (by omega)))
  have h₆ : Gates (C) y.2.1 z s B := by
    intro right
    obtain ⟨r, top, hr, hw, hg⟩ := hG right
    refine ⟨r, top, hr, hw, ?_⟩
    exact (congrArg (fun v => Gate (C).contour v right z s r B top)
      (originalPlaneSpatialContour_duration y.1.1)).mpr hg
  have hed := covered_first_levels (s := s) (B := B)
    (l := atDepth (rootSteps n y) j (i + 2)) (C) y.2.1 z h₁ h₂ h₃ (by omega)
    (gate_grid_spacing hb (i + 1)) (gate_grid_spacing hb i) (by omega) h₆
  exact he hed.symm

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
