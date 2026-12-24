import Papers.WP.Proof.Geometry.FourPointMovingProjection

noncomputable section
namespace WP.Geometry.ProjectiveNodal
open Matrix Set Topology
open scoped Manifold ContDiff

/-- The old patches at 0 and 1 lie in the finite projective chart; the patch at infinity
lies in the reciprocal projective chart. -/
def markedHyperplaneChart (i : Fin 3) : Bool := if i = 2 then true else false

theorem markedHyperplaneChart_source (i : Fin 3) (b : PLine)
    (hb : b ∈ range (basePatch i)) : b ∈ (lineChart (markedHyperplaneChart i)).source := by
  obtain ⟨u,rfl⟩ := hb
  fin_cases i
  · exact ProjectiveLineBundle.finite_mem_chart u.val
  · exact ProjectiveLineBundle.finite_mem_chart (1-u.val)
  · change basePatch 2 u ∈ (lineChart true).source
    rw [lineChart_source]
    exact ⟨u.val,rfl⟩

/-- Local nonvanishing corrections between the true marked covector frame and the standard
hyperplane frame; they will be verified against the actual derivative transitions. -/
def markedHyperplaneGaugeFormula : Fin 3 → Fin 4 → ℂ → ℂ :=
  ![![fun _ => 1, fun _ => 1, fun u => u-1, fun u => u-1],
    ![fun _ => -1, fun u => u-1, fun _ => 1, fun u => 1-u],
    ![fun _ => 1, fun _ => 1, fun u => u-1, fun u => u-1]]

def markedHyperplaneGauge (a : Fin 4) (i : Fin 3) (b : PLine) : ℂ :=
  markedHyperplaneGaugeFormula i a (baseScalarChart i b)

theorem markedHyperplaneGaugeFormula_ne_zero (i : Fin 3) (a : Fin 4) (u : ℂ) (hu : u ≠ 1) :
    markedHyperplaneGaugeFormula i a u ≠ 0 := by
  fin_cases i <;> fin_cases a <;>
    simp [markedHyperplaneGaugeFormula,sub_ne_zero,hu,hu.symm]

theorem markedHyperplaneGauge_ne_zero (a : Fin 4) (i : Fin 3) (b : PLine)
    (hb : b ∈ range (basePatch i)) : markedHyperplaneGauge a i b ≠ 0 := by
  obtain ⟨u,rfl⟩ := hb
  unfold markedHyperplaneGauge
  rw [baseScalarChart_basePatch]
  exact markedHyperplaneGaugeFormula_ne_zero i a u.val u.property

theorem markedHyperplaneGaugeFormula_analytic (i : Fin 3) (a : Fin 4) :
    ContDiff ℂ ω (markedHyperplaneGaugeFormula i a) := by
  fin_cases i <;> fin_cases a
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_id.sub contDiff_const
  · exact contDiff_id.sub contDiff_const
  · exact contDiff_const
  · exact contDiff_id.sub contDiff_const
  · exact contDiff_const
  · exact contDiff_const.sub contDiff_id
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_id.sub contDiff_const
  · exact contDiff_id.sub contDiff_const

theorem markedHyperplaneGauge_analyticOn (a : Fin 4) (i : Fin 3) :
    ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (markedHyperplaneGauge a i) (range (basePatch i)) := by
  change ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω
    (markedHyperplaneGaugeFormula i a ∘ baseScalarChart i) (range (basePatch i))
  rw [← baseScalarChart_source]
  exact (markedHyperplaneGaugeFormula_analytic i a).contMDiff.comp_contMDiffOn
    (baseScalarChart_analyticOn i)

end WP.Geometry.ProjectiveNodal
