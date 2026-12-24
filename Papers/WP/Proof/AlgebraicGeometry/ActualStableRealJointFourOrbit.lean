import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointOrbitGap

/-! Compute the actual integral of the three four-point orbits on the physical quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Pieces WP.External WP.V5.GenuineChildCut MeasureTheory

local notation "r₃" => (show 2 < 2 * 0 + 3 from by decide)
local notation "r₄" => (show 2 < 2 * 0 + 4 from by decide)
local notation "d₄" => (![1,0,0,0] : Fin 4 → ℕ)

open Leading WP.V5.Local WP.V5.Local.Statements BorderedWP
open scoped ENNReal

variable {S : Fixed} {D : S.Decomposition} {k : Fin (pantsDimension S.g S.n)}

abbrev fourSurface (L : Fin 4 → ℝ) (hL : ∀ i, 0 ≤ L i) : Fixed := ⟨0,4,r₄,L,hL⟩

def fourGap (L : Fin 4 → ℝ) (hL : ∀ i, 0 ≤ L i)
    (E : Fin 3 → (fourSurface L hL).Decomposition) (q : (fourSurface L hL).Q) :=
  ∑ i, orbitGap (E i) ⟨0,show 0 < pantsDimension 0 4 by decide⟩ (L 0) (L i.succ) q

theorem four_gap_mass (L : Fin 4 → ℝ) (hL : ∀ i, 0 ≤ L i)
    (E : Fin 3 → (fourSurface L hL).Decomposition) :
    (∫⁻ q, fourGap L hL E q ∂(fourSurface L hL).ν) =
      ∑ i : Fin 3, fourMarkedChannelMass (L 0) (L i.succ) := by
  let T := fourSurface L hL
  let a : Fin (pantsDimension T.g T.n) := ⟨0,show 0 < pantsDimension 0 4 by decide⟩
  let G (i : Fin 3) := orbitGap (E i) a (L 0) (L i.succ)
  have hm (i : Fin 3) : Measurable (G i) :=
    orbitGap_measurable (E i) a rfl _ _
  calc
    _ = ∑ i, ∫⁻ q, G i q ∂T.ν := by
      simpa only [tsum_fintype,fourGap] using
        lintegral_tsum (μ := T.ν) (fun i => (hm i).aemeasurable)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      exact orbitGap_mass (E i) a rfl _ _

theorem four_gap_polynomial (L : Fin 4 → ℝ) (hL : ∀ i, 0 ≤ L i)
    (E : Fin 3 → (fourSurface L hL).Decomposition) :
    (∫⁻ q, fourGap L hL E q ∂actualWPStableMeasure 0 4 r₄ L hL).toReal =
      ∑ d ∈ WP.degreeTuples 0 4, geometricBracket (jointClasses smoothRepresentatives 0 4) d *
        ∏ i, L i ^ (2 * d i) / ((4 : ℝ) ^ d i * (2 * d i + 1).factorial) := by
  rw [← four_channel_polynomial L (hL 0)]
  exact congrArg ENNReal.toReal (four_gap_mass L hL E)

theorem four_volume_iff_gap (L : Fin 4 → ℝ) (hL : ∀ i, 0 ≤ L i)
    (E : Fin 3 → (fourSurface L hL).Decomposition) :
    ((actualWPModuliMeasure 0 4 L Set.univ).toReal =
      ∑ d ∈ WP.degreeTuples 0 4, geometricBracket (jointClasses smoothRepresentatives 0 4) d *
        ∏ i, L i ^ (2 * d i) / ((4 : ℝ) ^ d i * (2 * d i + 1).factorial)) ↔
      (fourSurface L hL).ν Set.univ = ∫⁻ q, fourGap L hL E q ∂(fourSurface L hL).ν := by
  rw [four_volume_iff L hL,four_gap_mass]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
