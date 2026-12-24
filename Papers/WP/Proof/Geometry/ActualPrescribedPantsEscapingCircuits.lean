import Papers.WP.Proof.Geometry.ActualPantsMirrorBandGeometry
import Papers.WP.Proof.Geometry.ActualPantsReflectionTrace
import Papers.WP.Proof.Geometry.FiniteReflectionChamberHorizontalCircuit

/-! The three labelled mirror products are the actual monodromies of
circuits escaping arbitrarily far in their respective reflection bands. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped UpperHalfPlane MatrixGroups Matrix Topology unitInterval
open Set

namespace WP.V5.Local.BorderedSource

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicModel.Axial

/-- The three prescribed boundary words have actual escaping closed-loop
representatives, with their exact ordered reflection products upstairs. -/
theorem prescribedPantsMirrorPairs_escaping_circuits
    (R₀ R₁ r x : ℝ) (hR₀ : 0 < R₀) (hR₁ : 0 < R₁) (hr : 0 < r)
    (hRing : R₀ < R₁) (hInner : R₀ + r ≤ x) (hOuter : x + r ≤ R₁)
    (o : ℍ) (ho : ∀ i, 0 < ((prescribedPantsMirrorFrames R₀ R₁ r x hR₀ hR₁ hr i)⁻¹ • o).re) :
    let P := prescribedPantsMirrorFrames R₀ R₁ r x hR₀ hR₁ hr
    let Γ := finiteReflectionChamberEvenGroup P o ho
    let A := prescribedPantsMirrorPairs R₀ R₁ r x hR₀ hR₁ hr
    ∀ i : Fin 3, ∃ d : Γ, d.val = A i ∧
      ∀ K : Set (OrbitSurface Γ), IsCompact K →
        ∃ z : ℍ, ∃ q : Path z (d • z), ∀ t, OrbitSurface.projection Γ (q t) ∉ K := by
  let P := prescribedPantsMirrorFrames R₀ R₁ r x hR₀ hR₁ hr
  let A := prescribedPantsMirrorPairs R₀ R₁ r x hR₀ hR₁ hr
  let Γ := finiteReflectionChamberEvenGroup P o ho
  let δ := min R₀ r / 2
  have hδ : 0 < δ := div_pos (lt_min hR₀ hr) (by norm_num)
  have hδ₀ : δ < R₀ := by dsimp [δ]; linarith [min_le_left R₀ r]
  have hδr : δ < r := by dsimp [δ]; linarith [min_le_right R₀ r]
  have hDisjoint := prescribedPantsMirrorFrames_disjoint R₀ R₁ r x hR₀ hR₁ hr hRing hInner hOuter
  obtain ⟨hA₀, hA₁, hA₂⟩ := prescribedPantsMirrorPairs_readout R₀ R₁ r x hR₀ hR₁ hr
  have hRead (y : ℝ) (hy : 0 < y) (hyδ : y < δ) :
      let u₀ := Real.sqrt (R₀ ^ 2 - y ^ 2)
      let u₁ := Real.sqrt (R₁ ^ 2 - y ^ 2)
      let u := Real.sqrt (r ^ 2 - y ^ 2)
      (-u₁) < -u₀ ∧ -u₀ < u₀ ∧ u₀ < x - u ∧ x - u < x + u ∧ x + u < u₁ ∧
      ∀ a : ℝ, horizontalChamberPoint a y hy ∈ finiteReflectionChamber P ↔
        a ∈ Icc (-u₁) (-u₀) ∪ Icc u₀ (x - u) ∪ Icc (x + u) u₁ := by
    obtain ⟨h₀, h₁, h₂, h₃, h₄, he⟩ :=
      prescribedPantsReflectionChamber_three_horizontal_bands R₀ R₁ r x hR₀ hR₁ hr
        hRing hInner hOuter y hy (hyδ.trans hδ₀) (hyδ.trans hδr)
    exact ⟨h₀, h₁, h₂, h₃, h₄, Set.ext_iff.mp he⟩
  have hSq {R y : ℝ} (hy : 0 < y) (hR : y < R) :
      (Real.sqrt (R ^ 2 - y ^ 2)) ^ 2 = R ^ 2 - y ^ 2 := by
    apply Real.sq_sqrt
    nlinarith [mul_pos (sub_pos.mpr hR) (add_pos (hy.trans hR) hy)]
  have hArc₀ (y : ℝ) (hy : 0 < y) (hyδ : y < δ) :
      ∃ a b : ℝ, horizontalChamberPoint a y hy ∈ range (conjugateAxis (P 1)) ∧
        horizontalChamberPoint b y hy ∈ range (conjugateAxis (P 0)) ∧
        ∀ s ∈ uIcc a b, horizontalChamberPoint s y hy ∈ finiteReflectionChamber P := by
    let u₀ := Real.sqrt (R₀ ^ 2 - y ^ 2)
    let u₁ := Real.sqrt (R₁ ^ 2 - y ^ 2)
    obtain ⟨h₀, _, _, _, _, hM⟩ := hRead y hy hyδ
    refine ⟨-u₁, -u₀, ?_, ?_, ?_⟩
    · apply (prescribedPantsMirrorFrames_outer_axis R₀ R₁ r x hR₀ hR₁ hr _).mpr
      change (-u₁) ^ 2 + y ^ 2 = R₁ ^ 2
      nlinarith only [hSq hy ((hyδ.trans hδ₀).trans hRing)]
    · apply (prescribedPantsMirrorFrames_inner_axis R₀ R₁ r x hR₀ hR₁ hr _).mpr
      change (-u₀) ^ 2 + y ^ 2 = R₀ ^ 2
      nlinarith only [hSq hy (hyδ.trans hδ₀)]
    · intro s hs
      rw [uIcc_of_le h₀.le] at hs
      exact (hM s).mpr (Or.inl (Or.inl hs))
  have hArc₁ (y : ℝ) (hy : 0 < y) (hyδ : y < δ) :
      ∃ a b : ℝ, horizontalChamberPoint a y hy ∈ range (conjugateAxis (P 2)) ∧
        horizontalChamberPoint b y hy ∈ range (conjugateAxis (P 0)) ∧
        ∀ s ∈ uIcc a b, horizontalChamberPoint s y hy ∈ finiteReflectionChamber P := by
    let u₀ := Real.sqrt (R₀ ^ 2 - y ^ 2)
    let u := Real.sqrt (r ^ 2 - y ^ 2)
    obtain ⟨_, _, h₂, _, _, hM⟩ := hRead y hy hyδ
    refine ⟨x - u, u₀, ?_, ?_, ?_⟩
    · apply (prescribedPantsMirrorFrames_offset_axis R₀ R₁ r x hR₀ hR₁ hr _).mpr
      change (x - u - x) ^ 2 + y ^ 2 = r ^ 2
      nlinarith only [hSq hy (hyδ.trans hδr)]
    · apply (prescribedPantsMirrorFrames_inner_axis R₀ R₁ r x hR₀ hR₁ hr _).mpr
      change u₀ ^ 2 + y ^ 2 = R₀ ^ 2
      nlinarith only [hSq hy (hyδ.trans hδ₀)]
    · intro s hs
      rw [uIcc_comm, uIcc_of_le h₂.le] at hs
      exact (hM s).mpr (Or.inl (Or.inr hs))
  have hArc₂ (y : ℝ) (hy : 0 < y) (hyδ : y < δ) :
      ∃ a b : ℝ, horizontalChamberPoint a y hy ∈ range (conjugateAxis (P 1)) ∧
        horizontalChamberPoint b y hy ∈ range (conjugateAxis (P 2)) ∧
        ∀ s ∈ uIcc a b, horizontalChamberPoint s y hy ∈ finiteReflectionChamber P := by
    let u₁ := Real.sqrt (R₁ ^ 2 - y ^ 2)
    let u := Real.sqrt (r ^ 2 - y ^ 2)
    obtain ⟨_, _, _, _, h₄, hM⟩ := hRead y hy hyδ
    refine ⟨u₁, x + u, ?_, ?_, ?_⟩
    · apply (prescribedPantsMirrorFrames_outer_axis R₀ R₁ r x hR₀ hR₁ hr _).mpr
      change u₁ ^ 2 + y ^ 2 = R₁ ^ 2
      nlinarith only [hSq hy ((hyδ.trans hδ₀).trans hRing)]
    · apply (prescribedPantsMirrorFrames_offset_axis R₀ R₁ r x hR₀ hR₁ hr _).mpr
      change (x + u - x) ^ 2 + y ^ 2 = r ^ 2
      nlinarith only [hSq hy (hyδ.trans hδr)]
    · intro s hs
      rw [uIcc_comm, uIcc_of_le h₄.le] at hs
      exact (hM s).mpr (Or.inr hs)
  change ∀ i : Fin 3, ∃ d : Γ, d.val = A i ∧
    ∀ K : Set (OrbitSurface Γ), IsCompact K →
      ∃ z : ℍ, ∃ q : Path z (d • z), ∀ t, OrbitSurface.projection Γ (q t) ∉ K
  intro i
  fin_cases i
  · let d : Γ := ⟨A 0, finiteReflectionChamberEvenGroup_original P hDisjoint o ho 0 1 _ hA₀⟩
    exact ⟨d, rfl, finiteReflectionChamber_horizontal_pair_escapes P hDisjoint o ho 1 0 d hA₀
      δ hδ hArc₀⟩
  · let d : Γ := ⟨A 1, finiteReflectionChamberEvenGroup_original P hDisjoint o ho 0 2 _ hA₁⟩
    exact ⟨d, rfl, finiteReflectionChamber_horizontal_pair_escapes P hDisjoint o ho 2 0 d hA₁
      δ hδ hArc₁⟩
  · let d : Γ := ⟨A 2, finiteReflectionChamberEvenGroup_original P hDisjoint o ho 2 1 _ hA₂⟩
    exact ⟨d, rfl, finiteReflectionChamber_horizontal_pair_escapes P hDisjoint o ho 1 2 d hA₂
      δ hδ hArc₂⟩

end WP.V5.Local.BorderedSource
