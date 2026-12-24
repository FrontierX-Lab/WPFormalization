import Papers.WP.Proof.Geometry.Node.ProjectiveConicPositiveO1

/-! The original degree-one ratios between an arbitrary pair of projective
frames on one graded ring. Their compatibility compares different covers. -/

noncomputable section

set_option autoImplicit false

open AlgebraicGeometry HomogeneousLocalization

namespace WP.Geometry.ProjectiveConicO1

variable {A σ : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (G : ℕ → σ) [GradedRing G]

/-- The actual section `b / a` on the chosen open in `D⁺(a)`. -/
def mixedRatioOn (W : (Proj G).Opens) (a b : A) (ha : a ∈ G 1) (hb : b ∈ G 1)
    (hW : W ≤ Proj.basicOpen G a) : Γ(Proj G, W) :=
  ThreeChartLineSheaf.res (Proj G) hW
    (Proj.awayToSection G a (Away.mk G ha 1 b (by simpa using hb)))

theorem mixedRatioOn_restrict {V W : (Proj G).Opens} (h : V ≤ W)
    (a b : A) (ha : a ∈ G 1) (hb : b ∈ G 1) (hW : W ≤ Proj.basicOpen G a) :
    ThreeChartLineSheaf.res (Proj G) h (mixedRatioOn G W a b ha hb hW) =
      mixedRatioOn G V a b ha hb (h.trans hW) :=
  ThreeChartLineSheaf.res_res _ _ _ _

theorem mixedRatioOn_self (W : (Proj G).Opens) (a : A) (ha : a ∈ G 1)
    (hW : W ≤ Proj.basicOpen G a) : mixedRatioOn G W a a ha ha hW = 1 := by
  let x : Fin 3 → A := fun _ => a
  exact ratioOn_self G x (fun _ => ha) W 0 hW

/-- Ratios from different homogeneous coordinate tuples retain the same
multiplicative transition law on the actual triple overlap. -/
theorem mixedRatioOn_cocycle (W : (Proj G).Opens) (a b c : A)
    (ha : a ∈ G 1) (hb : b ∈ G 1) (hc : c ∈ G 1)
    (hWa : W ≤ Proj.basicOpen G a) (hWb : W ≤ Proj.basicOpen G b) :
    mixedRatioOn G W a b ha hb hWa * mixedRatioOn G W b c hb hc hWb =
      mixedRatioOn G W a c ha hc hWa := by
  let x : Fin 3 → A := ![a, b, c]
  have hx (i : Fin 3) : x i ∈ G 1 := by
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  exact ratioOn_cocycle G x hx W 0 1 2 hWa hWb

/-- Both original coordinates are invertible in the common chart, so the
actual ratio is a unit whose inverse is the reverse ratio. -/
def mixedRatioUnit (a b : A) (ha : a ∈ G 1) (hb : b ∈ G 1) :
    Γ(Proj G, Proj.basicOpen G a ⊓ Proj.basicOpen G b)ˣ where
  val := mixedRatioOn G _ a b ha hb inf_le_left
  inv := mixedRatioOn G _ b a hb ha inf_le_right
  val_inv := by rw [mixedRatioOn_cocycle, mixedRatioOn_self]
  inv_val := by rw [mixedRatioOn_cocycle, mixedRatioOn_self]

/-- Replacing coordinates by generators of the same ideal preserves the
actual projective basic-open cover. -/
theorem gradedProjectiveCover_of_span_eq (x y : Fin 3 → A)
    (hSpan : Ideal.span (Set.range x) = Ideal.span (Set.range y))
    (hCover : (⨆ i, coordinateOpen G x i) = ⊤) :
    (⨆ i, coordinateOpen G y i) = ⊤ := by
  classical
  apply le_antisymm le_top
  intro p _
  have hp : p ∈ (⨆ i, coordinateOpen G x i) := by rw [hCover]; trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hp
  have hi' : x i ∉ p.asHomogeneousIdeal.toIdeal := hi
  apply TopologicalSpace.Opens.mem_iSup.mpr
  by_contra h
  have hy : Ideal.span (Set.range y) ≤ p.asHomogeneousIdeal.toIdeal := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j, rfl⟩
    by_contra hj
    exact h ⟨j, hj⟩
  apply hi'
  rw [← hSpan] at hy
  exact hy (Ideal.subset_span ⟨i, rfl⟩)

end WP.Geometry.ProjectiveConicO1
