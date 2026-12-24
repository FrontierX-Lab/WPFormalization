import Papers.WP.Proof.Geometry.ProjectiveNodalChart
import Mathlib.Topology.Maps.Proper.Basic

/-! Closedness and properness of the previously constructed actual nodal family.
The proof uses the four ordinary affine/inverse coordinate patches of P¹ × P¹,
including the double-infinity ambient patch (which contains no fiber point at its origin). -/

noncomputable section
namespace WP.Geometry.ProjectiveNodal

open OnePoint Set Topology
open OnePointMobiusTopology

theorem equation_reciprocal_left (t u y : ℂ) :
    Equation t (reciprocal (u : PLine)) (y : PLine) ↔ y = t * u := by
  by_cases hu : u = 0
  · subst u
    simp
  · rw [reciprocal_coe u hu, equation_finite, inv_mul_eq_iff_eq_mul₀ hu]
    rw [mul_comm u t]

theorem equation_reciprocal_right (t x v : ℂ) :
    Equation t (x : PLine) (reciprocal (v : PLine)) ↔ x = t * v := by
  rw [equation_symm, equation_reciprocal_left]

theorem equation_reciprocal_both (t u v : ℂ) :
    Equation t (reciprocal (u : PLine)) (reciprocal (v : PLine)) ↔ 1 = t * u * v := by
  by_cases hu : u = 0
  · subst u
    by_cases hv : v = 0
    · subst v; simp
    · rw [reciprocal_coe v hv]
      simp [hv]
  · by_cases hv : v = 0
    · subst v
      rw [reciprocal_coe u hu]
      simp [hu]
    · rw [reciprocal_coe v hv, equation_reciprocal_left]
      constructor
      · intro h
        calc
          1 = v⁻¹ * v := (inv_mul_cancel₀ hv).symm
          _ = t * u * v := by rw [h]
      · intro h
        rw [inv_eq_one_div]
        exact (div_eq_iff hv).mpr h

/-- The two actual affine patches of the original compactified complex line. -/
def pointPatch (inverse : Bool) (z : ℂ) : PLine :=
  if inverse then reciprocal (z : PLine) else (z : PLine)

theorem pointPatch_isOpenEmbedding (inverse : Bool) : IsOpenEmbedding (pointPatch inverse) := by
  cases inverse
  · exact OnePoint.isOpenEmbedding_coe
  · exact reciprocalHomeomorph.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe

theorem pointPatch_cover (x : PLine) : ∃ i z, pointPatch i z = x := by
  cases x using OnePoint.rec with
  | infty => exact ⟨true, 0, reciprocal_zero⟩
  | coe z => exact ⟨false, z, rfl⟩

def ambientPatch (i : Bool × Bool) (p : ℂ × (ℂ × ℂ)) : ℂ × (PLine × PLine) :=
  (p.1, (pointPatch i.1 p.2.1, pointPatch i.2 p.2.2))

theorem ambientPatch_isOpenEmbedding (i : Bool × Bool) : IsOpenEmbedding (ambientPatch i) :=
  IsOpenEmbedding.id.prodMap
    ((pointPatch_isOpenEmbedding i.1).prodMap (pointPatch_isOpenEmbedding i.2))

theorem ambientPatch_cover (p : ℂ × (PLine × PLine)) : ∃ i z, ambientPatch i z = p := by
  obtain ⟨i, x, hx⟩ := pointPatch_cover p.2.1
  obtain ⟨j, y, hy⟩ := pointPatch_cover p.2.2
  exact ⟨(i, j), (p.1, (x, y)), Prod.ext rfl (Prod.ext hx hy)⟩

theorem equation_closed_in_ambientPatch (i : Bool × Bool) :
    IsClosed ((ambientPatch i) ⁻¹' {p | Equation p.1 p.2.1 p.2.2}) := by
  rcases i with ⟨i, j⟩
  cases i <;> cases j
  · change IsClosed {p : ℂ × (ℂ × ℂ) | p.2.1 * p.2.2 = p.1}
    exact isClosed_eq ((continuous_fst.comp continuous_snd).mul
      (continuous_snd.comp continuous_snd)) continuous_fst
  · change IsClosed {p : ℂ × (ℂ × ℂ) | Equation p.1 (p.2.1 : PLine) (reciprocal (p.2.2 : PLine))}
    simp_rw [equation_reciprocal_right]
    exact isClosed_eq (continuous_fst.comp continuous_snd)
      (continuous_fst.mul (continuous_snd.comp continuous_snd))
  · change IsClosed {p : ℂ × (ℂ × ℂ) | Equation p.1 (reciprocal (p.2.1 : PLine)) (p.2.2 : PLine)}
    simp_rw [equation_reciprocal_left]
    exact isClosed_eq (continuous_snd.comp continuous_snd)
      (continuous_fst.mul (continuous_fst.comp continuous_snd))
  · change IsClosed {p : ℂ × (ℂ × ℂ) | Equation p.1 (reciprocal (p.2.1 : PLine)) (reciprocal (p.2.2 : PLine))}
    simp_rw [equation_reciprocal_both]
    exact isClosed_eq continuous_const
      ((continuous_fst.mul (continuous_fst.comp continuous_snd)).mul
        (continuous_snd.comp continuous_snd))

/-- The actual total space is a closed subset of C × (P¹ × P¹). -/
theorem equation_isClosed : IsClosed {p : ℂ × (PLine × PLine) | Equation p.1 p.2.1 p.2.2} := by
  rw [← isOpen_compl_iff]
  have he : {p : ℂ × (PLine × PLine) | Equation p.1 p.2.1 p.2.2}ᶜ =
      ⋃ i : Bool × Bool, ambientPatch i ''
        ((ambientPatch i) ⁻¹' {p | Equation p.1 p.2.1 p.2.2})ᶜ := by
    ext p
    constructor
    · intro hp
      obtain ⟨i, z, rfl⟩ := ambientPatch_cover p
      exact mem_iUnion.mpr ⟨i, z, hp, rfl⟩
    · intro hp
      obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.mp hp
      exact hz
  rw [he]
  exact isOpen_iUnion fun i => (ambientPatch_isOpenEmbedding i).isOpenMap _
    (equation_closed_in_ambientPatch i).isOpen_compl

/-- Properness is proved from closedness in a product with the compact P¹ × P¹. -/
theorem parameter_isProperMap : IsProperMap parameter :=
  isProperMap_fst_of_compactSpace.comp equation_isClosed.isProperMap_subtypeVal

theorem parameter_isClosedMap : IsClosedMap parameter := parameter_isProperMap.isClosedMap

theorem parameter_preimage_compact {K : Set ℂ} (hK : IsCompact K) :
    IsCompact (parameter ⁻¹' K) := parameter_isProperMap.isCompact_preimage hK

end WP.Geometry.ProjectiveNodal
