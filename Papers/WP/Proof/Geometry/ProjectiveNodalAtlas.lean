import Papers.WP.Proof.Geometry.ProjectiveNodalInfinity
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

noncomputable section
namespace WP.Geometry.ProjectiveNodal

open Matrix Set Topology IsManifold
open OnePointMobiusTopology
open scoped Manifold ContDiff

@[simp] theorem reciprocal_reciprocal (x : PLine) : reciprocal (reciprocal x) = x :=
  reciprocal_involutive x

@[simp] theorem affineTotal_val (z : ℂ × ℂ) :
    (affineTotal z).val = (z.1 * z.2, ((z.1 : PLine), (z.2 : PLine))) := rfl

@[simp] theorem leftInfinity_val (z : ℂ × ℂ) :
    (leftInfinity z).val = (z.1, (reciprocal (z.2 : PLine), ((z.1 * z.2 : ℂ) : PLine))) := rfl

@[simp] theorem rightInfinity_val (z : ℂ × ℂ) :
    (rightInfinity z).val = (z.1, (((z.1 * z.2 : ℂ) : PLine), reciprocal (z.2 : PLine))) := rfl

def finiteValue (x : PLine) : ℂ := x.elim 0 id

@[simp] theorem finiteValue_coe (x : ℂ) : finiteValue (x : PLine) = x := rfl

@[simp] theorem finiteValue_reciprocal_coe (x : ℂ) :
    finiteValue (reciprocal (x : PLine)) = x⁻¹ := by
  by_cases hx : x = 0
  · subst x; simp [finiteValue]
  · rw [reciprocal_coe x hx, finiteValue_coe]

def parametrization : Fin 3 → (ℂ × ℂ) → Total := ![affineTotal, leftInfinity, rightInfinity]

theorem parametrization_isOpenEmbedding (i : Fin 3) : IsOpenEmbedding (parametrization i) := by
  fin_cases i
  · exact affineTotal_isOpenEmbedding
  · exact leftInfinity_isOpenEmbedding
  · exact rightInfinity_isOpenEmbedding

def coordinates : Fin 3 → Total → (ℂ × ℂ) :=
  ![fun p => (finiteValue p.val.2.1, finiteValue p.val.2.2),
    fun p => (p.val.1, finiteValue (reciprocal p.val.2.1)),
    fun p => (p.val.1, finiteValue (reciprocal p.val.2.2))]

theorem coordinates_parametrization (i : Fin 3) (z : ℂ × ℂ) :
    coordinates i (parametrization i z) = z := by
  fin_cases i
  · rfl
  · change (z.1, finiteValue (reciprocal (reciprocal (z.2 : PLine)))) = z
    rw [reciprocal_involutive, finiteValue_coe]
  · change (z.1, finiteValue (reciprocal (reciprocal (z.2 : PLine)))) = z
    rw [reciprocal_involutive, finiteValue_coe]

def totalChart (i : Fin 3) : OpenPartialHomeomorph Total (ℂ × ℂ) :=
  ((parametrization_isOpenEmbedding i).toOpenPartialHomeomorph (parametrization i)).symm

@[simp] theorem totalChart_source (i : Fin 3) :
    (totalChart i).source = range (parametrization i) := by
  simp [totalChart]

@[simp] theorem totalChart_target (i : Fin 3) : (totalChart i).target = univ := rfl

@[simp] theorem totalChart_symm_apply (i : Fin 3) (z : ℂ × ℂ) :
    (totalChart i).symm z = parametrization i z := rfl

@[simp] theorem totalChart_symm_coe (i : Fin 3) :
    ⇑(totalChart i).symm = parametrization i := rfl

@[simp] theorem totalChart_parametrization (i : Fin 3) (z : ℂ × ℂ) :
    totalChart i (parametrization i z) = z :=
  (parametrization_isOpenEmbedding i).toOpenPartialHomeomorph_left_inv (parametrization i)

theorem totalChart_eq_coordinates (i : Fin 3) (p : Total) (hp : p ∈ (totalChart i).source) :
    totalChart i p = coordinates i p := by
  have he : parametrization i (totalChart i p) = p := (totalChart i).left_inv hp
  calc
    totalChart i p = coordinates i (parametrization i (totalChart i p)) :=
      (coordinates_parametrization i _).symm
    _ = coordinates i p := congrArg (coordinates i) he

def overlap : Fin 3 → Fin 3 → Set (ℂ × ℂ) :=
  ![![univ, {z | z.1 ≠ 0}, {z | z.2 ≠ 0}],
    ![{z | z.2 ≠ 0}, univ, {z | z.1 * z.2 ≠ 0}],
    ![{z | z.2 ≠ 0}, {z | z.1 * z.2 ≠ 0}, univ]]

theorem totalChart_transition_source (i j : Fin 3) :
    ((totalChart i).symm.trans (totalChart j)).source = overlap i j := by
  have he : ((totalChart i).symm.trans (totalChart j)).source =
      (parametrization i) ⁻¹' range (parametrization j) := by
    simp
  rw [he]
  fin_cases i <;> fin_cases j <;>
    ext z <;>
    simp [parametrization, overlap, affineTotal_range, leftInfinity_range, rightInfinity_range,
      reciprocal_eq_infty_iff,
      reciprocal_coe_ne_zero]

def transitionFormula : Fin 3 → Fin 3 → (ℂ × ℂ) → (ℂ × ℂ) :=
  ![![id, fun z => (z.1 * z.2, z.1⁻¹), fun z => (z.1 * z.2, z.2⁻¹)],
    ![fun z => (z.2⁻¹, z.1 * z.2), id, fun z => (z.1, (z.1 * z.2)⁻¹)],
    ![fun z => (z.1 * z.2, z.2⁻¹), fun z => (z.1, (z.1 * z.2)⁻¹), id]]

theorem coordinates_parametrization_formula (i j : Fin 3) (z : ℂ × ℂ) :
    coordinates j (parametrization i z) = transitionFormula i j z := by
  fin_cases i <;> fin_cases j <;>
    simp [coordinates, parametrization, transitionFormula]

theorem totalChart_transition_formula (i j : Fin 3) (z : ℂ × ℂ) (hz : z ∈ overlap i j) :
    ((totalChart i).symm.trans (totalChart j)) z = transitionFormula i j z := by
  have hzs : z ∈ ((totalChart i).symm.trans (totalChart j)).source := by
    rwa [totalChart_transition_source]
  have hm : parametrization i z ∈ (totalChart j).source := hzs.2
  change totalChart j (parametrization i z) = _
  rw [totalChart_eq_coordinates j _ hm, coordinates_parametrization_formula]

theorem transitionFormula_analytic (i j : Fin 3) :
    ContDiffOn ℂ ω (transitionFormula i j) (overlap i j) := by
  fin_cases i <;> fin_cases j
  · exact contDiff_id.contDiffOn
  · exact (contDiff_fst.mul contDiff_snd).contDiffOn.prodMk
      (contDiff_fst.contDiffOn.inv fun _ h => h)
  · exact (contDiff_fst.mul contDiff_snd).contDiffOn.prodMk
      (contDiff_snd.contDiffOn.inv fun _ h => h)
  · exact (contDiff_snd.contDiffOn.inv fun _ h => h).prodMk
      (contDiff_fst.mul contDiff_snd).contDiffOn
  · exact contDiff_id.contDiffOn
  · exact contDiff_fst.contDiffOn.prodMk
      ((contDiff_fst.mul contDiff_snd).contDiffOn.inv fun _ h => h)
  · exact (contDiff_fst.mul contDiff_snd).contDiffOn.prodMk
      (contDiff_snd.contDiffOn.inv fun _ h => h)
  · exact contDiff_fst.contDiffOn.prodMk
      ((contDiff_fst.mul contDiff_snd).contDiffOn.inv fun _ h => h)
  · exact contDiff_id.contDiffOn

theorem totalChart_transition_analytic (i j : Fin 3) :
    ContDiffOn ℂ ω ((totalChart i).symm.trans (totalChart j))
      ((totalChart i).symm.trans (totalChart j)).source := by
  rw [totalChart_transition_source]
  exact (transitionFormula_analytic i j).congr (fun z hz => totalChart_transition_formula i j z hz)

theorem exists_totalChart (p : Total) : ∃ i : Fin 3, p ∈ (totalChart i).source := by
  rcases total_chart_cover p with h | h | h
  · exact ⟨0, by rw [totalChart_source]; exact h⟩
  · exact ⟨1, by rw [totalChart_source]; exact h⟩
  · exact ⟨2, by rw [totalChart_source]; exact h⟩

/-- The actual three-chart complex atlas, keeping the original subspace topology. -/
instance totalChartedSpace : ChartedSpace (ℂ × ℂ) Total where
  atlas := range totalChart
  chartAt p := totalChart (Classical.choose (exists_totalChart p))
  mem_chart_source p := Classical.choose_spec (exists_totalChart p)
  chart_mem_atlas _ := ⟨_, rfl⟩

instance totalComplexAnalytic : IsManifold 𝓘(ℂ, ℂ × ℂ) ω Total := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp, preimage_id, range_id, inter_univ] using totalChart_transition_analytic i j

end WP.Geometry.ProjectiveNodal
