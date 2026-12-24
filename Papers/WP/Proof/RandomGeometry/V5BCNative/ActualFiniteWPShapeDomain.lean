import Papers.WP.Proof.RandomGeometry.V5BCNative.LegacyBase.BCFinitePrefixProbability
import Papers.WP.Proof.RandomGeometry.V5BCNative.Common.AngleSpine

/-! The original strict finite angle cells are open in their existing
finite coordinate spaces, including the original incoming type zero. -/

noncomputable section
set_option autoImplicit false

open Set

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common

private def strictShapeOpenDomain : (s : Shape) → Set (ℝ × Coordinates s)
  | .nil => {p | p.1 < Real.pi}
  | .node () l r => {p |
      p.1 < Real.pi ∧
      0 < (firstAngles l r p.2).1 ∧ 0 < (firstAngles l r p.2).2 ∧
      p.1 < (firstAngles l r p.2).1 + (firstAngles l r p.2).2 ∧
      (firstAngles l r p.2).1 + (firstAngles l r p.2).2 < Real.pi ∧
      ((firstAngles l r p.2).1,leftCoordinates l r p.2) ∈ strictShapeOpenDomain l ∧
      ((firstAngles l r p.2).2,rightCoordinates l r p.2) ∈ strictShapeOpenDomain r}

private theorem strict_shape_open_domain (s : Shape) :
    IsOpen (strictShapeOpenDomain s) := by
  induction s with
  | nil => exact isOpen_lt continuous_fst continuous_const
  | node u l r hL hR =>
    cases u
    let a (p : ℝ × Coordinates (.node () l r)) := (firstAngles l r p.2).1
    let b (p : ℝ × Coordinates (.node () l r)) := (firstAngles l r p.2).2
    have ha : Continuous a := ((WP.V5.BC.continuous_firstAngles l r).comp continuous_snd).fst
    have hb : Continuous b := ((WP.V5.BC.continuous_firstAngles l r).comp continuous_snd).snd
    have hl := hL.preimage
      (ha.prodMk ((WP.V5.BC.continuous_leftCoordinates l r).comp continuous_snd))
    have hr := hR.preimage
      (hb.prodMk ((WP.V5.BC.continuous_rightCoordinates l r).comp continuous_snd))
    exact (isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt continuous_const ha).inter ((isOpen_lt continuous_const hb).inter
        ((isOpen_lt continuous_fst (ha.add hb)).inter
          ((isOpen_lt (ha.add hb) continuous_const).inter (hl.inter hr)))))

private theorem strict_shape_mem_open_domain (s : Shape) (θ : ℝ) (x : Coordinates s) :
    StrictAdmissible θ s x ↔ 0 ≤ θ ∧ (θ,x) ∈ strictShapeOpenDomain s := by
  induction s generalizing θ with
  | nil => rfl
  | node u l r hl hr =>
    cases u
    change (0 ≤ θ ∧ θ < Real.pi ∧ 0 < (firstAngles l r x).1 ∧ 0 < (firstAngles l r x).2 ∧
      θ < (firstAngles l r x).1 + (firstAngles l r x).2 ∧
      (firstAngles l r x).1 + (firstAngles l r x).2 < Real.pi ∧
      StrictAdmissible (firstAngles l r x).1 l (leftCoordinates l r x) ∧
      StrictAdmissible (firstAngles l r x).2 r (rightCoordinates l r x)) ↔ _
    rw [hl,hr]
    constructor
    · rintro ⟨hθ,hπ,ha,hb,hθsum,hsum,⟨_,hL⟩,⟨_,hR⟩⟩
      exact ⟨hθ,hπ,ha,hb,hθsum,hsum,hL,hR⟩
    · rintro ⟨hθ,hπ,ha,hb,hθsum,hsum,hL,hR⟩
      exact ⟨hθ,hπ,ha,hb,hθsum,hsum,⟨ha.le,hL⟩,⟨hb.le,hR⟩⟩

/-- The strict admissibility conditions define an open cell at a fixed
nonnegative original incoming angle. -/
theorem isOpen_actual_finite_strict_shape (s : Shape) {θ : ℝ} (hθ : 0 ≤ θ) :
    IsOpen {x | StrictAdmissible θ s x} := by
  have hDef : {x | StrictAdmissible θ s x} =
      (fun x => (θ,x)) ⁻¹' strictShapeOpenDomain s := by
    ext x
    exact (strict_shape_mem_open_domain s θ x).trans ⟨And.right,fun h => ⟨hθ,h⟩⟩
  rw [hDef]
  exact (strict_shape_open_domain s).preimage (continuous_const.prodMk continuous_id)

end WP.V5.Brownian.BC.FiniteForestGeometry
