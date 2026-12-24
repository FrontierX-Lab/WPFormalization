import Papers.WP.Proof.Geometry.ProjectiveNodalGluing

noncomputable section
namespace WP.Geometry.ProjectiveNodal

open Matrix OnePoint Set

/-- The four actual sections: (∞,0), (0,∞), (1,t), (t,1). -/
def mark (t : ℂ) : Fin 4 → Fiber t :=
  ![⟨(∞, ((0 : ℂ) : PLine)), rfl⟩,
    ⟨(((0 : ℂ) : PLine), ∞), rfl⟩,
    ⟨(((1 : ℂ) : PLine), (t : PLine)), by simp⟩,
    ⟨((t : PLine), ((1 : ℂ) : PLine)), by simp⟩]

theorem mark_injective (t : ℂ) (ht : t ≠ 1) : Function.Injective (mark t) := by
  intro i j h
  have hx := congrArg (fun p : Fiber t => p.val.1) h
  have hy := congrArg (fun p : Fiber t => p.val.2) h
  clear h
  fin_cases i <;> fin_cases j <;> simp_all [mark]

def markedConfiguration (t : ℂ) (ht : t ≠ 1) : Fin 4 ↪ Fiber t :=
  ⟨mark t, mark_injective t ht⟩

theorem mark_injective_iff (t : ℂ) : Function.Injective (mark t) ↔ t ≠ 1 := by
  constructor
  · intro h ht
    subst t
    have he : mark 1 2 = mark 1 3 := rfl
    exact (by decide : (2 : Fin 4) ≠ 3) (h he)
  · exact mark_injective t

/-- Genuine sections into the total family, with the original subspace topology. -/
def sectionMap (i : Fin 4) (t : ℂ) : Total := ⟨(t, (mark t i).val), (mark t i).property⟩

@[simp] theorem parameter_sectionMap (i : Fin 4) (t : ℂ) : parameter (sectionMap i t) = t := rfl

theorem continuous_sectionMap (i : Fin 4) : Continuous (sectionMap i) := by
  fin_cases i <;>
    apply Continuous.subtype_mk <;>
    change Continuous (fun t : ℂ => (_, (_, _))) <;>
    fun_prop

@[simp] theorem mark_zero_left_infty : mark 0 0 = leftComponent ∞ := rfl
@[simp] theorem mark_zero_right_infty : mark 0 1 = rightComponent ∞ := rfl
@[simp] theorem mark_zero_left_one : mark 0 2 = leftComponent ((1 : ℂ) : PLine) := rfl
@[simp] theorem mark_zero_right_one : mark 0 3 = rightComponent ((1 : ℂ) : PLine) := rfl

theorem mark_zero_ne_node (i : Fin 4) : mark 0 i ≠ node := by
  intro h
  have hp := congrArg Subtype.val h
  fin_cases i <;> simp [mark, node, leftComponent] at hp

/-- On each component, the node and its two markings form three distinct actual points. -/
def componentSpecialPoints : Fin 3 ↪ PLine where
  toFun := ![∞, ((0 : ℂ) : PLine), ((1 : ℂ) : PLine)]
  inj' := by intro i j h; fin_cases i <;> fin_cases j <;> simp_all

theorem left_special_points (x : PLine) :
    (leftComponent x = node ∨ ∃ i : Fin 4, leftComponent x = mark 0 i) ↔
      x ∈ range componentSpecialPoints := by
  constructor
  · rintro (h | ⟨i, h⟩)
    · exact ⟨1, (leftComponent_injective h).symm⟩
    · fin_cases i
      · exact ⟨0, (leftComponent_injective h).symm⟩
      · have hf := ((left_eq_right_iff x ∞).mp h).2
        simp at hf
      · exact ⟨2, (leftComponent_injective h).symm⟩
      · have hf := ((left_eq_right_iff x ((1 : ℂ) : PLine)).mp h).2
        simp at hf
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact Or.inr ⟨0, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨2, rfl⟩

theorem right_special_points (y : PLine) :
    (rightComponent y = node ∨ ∃ i : Fin 4, rightComponent y = mark 0 i) ↔
      y ∈ range componentSpecialPoints := by
  constructor
  · rintro (h | ⟨i, h⟩)
    · exact ⟨1, (rightComponent_injective h).symm⟩
    · fin_cases i
      · have hf := ((left_eq_right_iff ∞ y).mp h.symm).1
        simp at hf
      · exact ⟨0, (rightComponent_injective h).symm⟩
      · have hf := ((left_eq_right_iff ((1 : ℂ) : PLine) y).mp h.symm).1
        simp at hf
      · exact ⟨2, (rightComponent_injective h).symm⟩
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact Or.inr ⟨1, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨3, rfl⟩

/-- The precise boundary partition of these four labels. -/
theorem mark_zero_on_left_iff (i : Fin 4) :
    mark 0 i ∈ range leftComponent ↔ i = 0 ∨ i = 2 := by
  fin_cases i
  · simp
  · constructor
    · rintro ⟨x, h⟩; have := ((left_eq_right_iff x ∞).mp h).2; simp at this
    · simp
  · simp
  · constructor
    · rintro ⟨x, h⟩; have := ((left_eq_right_iff x ((1 : ℂ) : PLine)).mp h).2; simp at this
    · simp

theorem mark_zero_on_right_iff (i : Fin 4) :
    mark 0 i ∈ range rightComponent ↔ i = 1 ∨ i = 3 := by
  fin_cases i
  · constructor
    · rintro ⟨x, h⟩; have := ((left_eq_right_iff ∞ x).mp h.symm).1; simp at this
    · simp
  · simp
  · constructor
    · rintro ⟨x, h⟩; have := ((left_eq_right_iff ((1 : ℂ) : PLine) x).mp h.symm).1; simp at this
    · simp
  · simp

/-- The nonzero marked fiber identifies with the earlier actual normalized configuration. -/
theorem smooth_marks_canonical (t : ProjectiveQuadruple.Parameter ℂ) (i : Fin 4) :
    (smoothFiberHomeomorph t.val t.property.1).symm (mark t.val i) =
      ProjectiveQuadruple.canonical t i := by
  fin_cases i <;> rfl

def smoothMarkedConfiguration (t : ProjectiveQuadruple.Parameter ℂ) :
    ProjectiveQuadruple.Configuration ℂ :=
  (markedConfiguration t.val t.property.2).trans
    (smoothFiberHomeomorph t.val t.property.1).symm.toEquiv.toEmbedding

theorem smoothMarkedConfiguration_eq_canonical (t : ProjectiveQuadruple.Parameter ℂ) :
    smoothMarkedConfiguration t = ProjectiveQuadruple.canonical t := by
  apply Function.Embedding.ext
  exact smooth_marks_canonical t

/-- The parameter is exactly the earlier convention for the actual orbit cross-ratio. -/
theorem smoothMarkedConfiguration_crossRatio (t : ProjectiveQuadruple.Parameter ℂ) :
    ProjectiveQuadruple.crossRatio (smoothMarkedConfiguration t) = t := by
  rw [smoothMarkedConfiguration_eq_canonical, ProjectiveQuadruple.crossRatio_canonical]

end WP.Geometry.ProjectiveNodal
