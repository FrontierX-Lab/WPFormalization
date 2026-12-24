import Papers.WP.Proof.Geometry.FiniteReflectionChamberPairCircuit

/-! Horizontal arcs at arbitrarily low positive height give actual escaping
circuits with specified original reflection-product monodromy. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped UpperHalfPlane MatrixGroups Topology unitInterval
open Set

namespace WP.Geometry.HyperbolicModel.ConvexDomain

open Axial

def horizontalChamberPoint (a y : ℝ) (hy : 0 < y) : ℍ := ⟨⟨a, y⟩, hy⟩

/-- If the two actual endpoint walls bound a horizontal subarc at every
sufficiently low height, its literal product is an escaping deck circuit. -/
theorem finiteReflectionChamber_horizontal_pair_escapes {ι : Type*} [Finite ι]
    (P : ι → SL(2, ℝ))
    (hDisjoint : Pairwise fun i j =>
      Disjoint {z : ℍ | ((P i)⁻¹ • z).re ≤ 0} {z : ℍ | ((P j)⁻¹ • z).re ≤ 0})
    (o : ℍ) (ho : ∀ i, 0 < ((P i)⁻¹ • o).re) (i j : ι)
    (A : finiteReflectionChamberEvenGroup P o ho)
    (hA : Matrix.SpecialLinearGroup.mapGL ℝ A.val = reflectionLift (P j) * reflectionLift (P i))
    (δ : ℝ) (hδ : 0 < δ)
    (hSeg : ∀ y : ℝ, ∀ hy : 0 < y, y < δ → ∃ a b : ℝ,
      horizontalChamberPoint a y hy ∈ range (conjugateAxis (P i)) ∧
      horizontalChamberPoint b y hy ∈ range (conjugateAxis (P j)) ∧
      ∀ s ∈ uIcc a b, horizontalChamberPoint s y hy ∈ finiteReflectionChamber P)
    (K : Set (OrbitSurface (finiteReflectionChamberEvenGroup P o ho))) (hK : IsCompact K) :
    ∃ x : ℍ, ∃ q : Path x (A • x), ∀ t, OrbitSurface.projection _ (q t) ∉ K := by
  let G := finiteReflectionChamberEvenGroup P o ho
  let π := OrbitSurface.projection G
  let C := finiteReflectionChamber P
  obtain ⟨F, hF, hFL, hFR, _⟩ := exists_finiteReflectionChamberFold P hDisjoint o ho j
  let h : OrbitSurface G → ℝ := fun z => (F z).val.im
  have hh : Continuous h := UpperHalfPlane.continuous_im.comp (continuous_subtype_val.comp hF)
  have hMin : ∃ ε : ℝ, 0 < ε ∧ ε ≤ δ ∧ ∀ z ∈ K, ε ≤ h z := by
    by_cases hne : K.Nonempty
    · obtain ⟨z, _, hz⟩ := hK.exists_isMinOn hne hh.continuousOn
      exact ⟨min δ (h z), lt_min hδ (F z).val.im_pos, min_le_left _ _,
        fun w hw => (min_le_right _ _).trans (hz hw)⟩
    · exact ⟨δ, hδ, le_rfl, fun z hz => (hne ⟨z, hz⟩).elim⟩
  obtain ⟨ε, hε, hεδ, hKLow⟩ := hMin
  let y := ε / 2
  have hy : 0 < y := by dsimp [y]; positivity
  have hyε : y < ε := by dsimp [y]; linarith
  obtain ⟨a, b, ha, hb, hArc⟩ := hSeg y hy (hyε.trans_le hεδ)
  let x₀ : C := ⟨horizontalChamberPoint a y hy, hArc a left_mem_uIcc⟩
  let x₁ : C := ⟨horizontalChamberPoint b y hy, hArc b right_mem_uIcc⟩
  let coord (t : unitInterval) := (1 - t.val) * a + t.val * b
  have hCoord (t : unitInterval) : coord t ∈ uIcc a b := by
    rw [← segment_eq_uIcc]
    exact ⟨1 - t.val, t.val, sub_nonneg.mpr t.property.2, t.property.1,
      by ring, by simp [coord, smul_eq_mul]⟩
  let z₀ (t : unitInterval) : ℍ := horizontalChamberPoint (coord t) y hy
  have hz : Continuous z₀ := by
    apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    have hV : UpperHalfPlane.coe ∘ z₀ = fun t : unitInterval =>
        (coord t : ℂ) + (y : ℂ) * Complex.I := by
      funext t
      apply Complex.ext <;> simp [z₀, horizontalChamberPoint]
    rw [hV]
    dsimp [coord]
    fun_prop
  let p : Path x₀ x₁ := {
    toFun := fun t => ⟨z₀ t, hArc _ (hCoord t)⟩
    continuous_toFun := hz.subtype_mk _
    source' := by
      apply Subtype.ext
      change horizontalChamberPoint (coord 0) y hy = horizontalChamberPoint a y hy
      simp [coord]
    target' := by
      apply Subtype.ext
      change horizontalChamberPoint (coord 1) y hy = horizontalChamberPoint b y hy
      simp [coord] }
  obtain ⟨q, hQ⟩ := finiteReflectionChamberPairCircuit P o ho i j A hA x₀ x₁ p ha hb F hFL hFR
  refine ⟨x₀.val, q, fun t ht => ?_⟩
  obtain ⟨u, hu⟩ := hQ t
  have he : h (π (q t)) = y := by
    change (F (π (q t))).val.im = y
    rw [← hu]
    rfl
  exact hyε.not_ge (he ▸ hKLow _ ht)

end WP.Geometry.HyperbolicModel.ConvexDomain
