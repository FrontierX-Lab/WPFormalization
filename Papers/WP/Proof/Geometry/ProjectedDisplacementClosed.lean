import Papers.WP.Proof.Geometry.HyperbolicBoundedDeckElements
import Mathlib.Topology.LocallyFinite

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric

namespace WP.Geometry.HyperbolicCusps
open HyperbolicModel HyperbolicModel.FreeLoops

/-- Actual bounded deck-displacement sets form a locally finite family.
This uses discreteness and proper discontinuity, without finite area. -/
theorem locallyFinite_deckDisplacementSublevels (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] (R : ℝ) :
    LocallyFinite (fun γ : Γ => {z : ℍ | dist z ((γ : SL(2, ℝ)) • z) ≤ R}) := by
  intro z
  refine ⟨ball z 1, ball_mem_nhds z (by norm_num),
    (finite_bounded_deck_displacement Γ z (R + 2)).subset ?_⟩
  rintro γ ⟨w, hw, hwz⟩
  have hnear : dist z w < 1 := by simpa only [mem_ball, dist_comm] using hwz
  have hmove : dist z ((γ : SL(2, ℝ)) • z) ≤
      dist z w + dist w ((γ : SL(2, ℝ)) • w) + dist w z := by
    calc
      _ ≤ dist z w + dist w ((γ : SL(2, ℝ)) • z) := dist_triangle _ _ _
      _ ≤ dist z w + (dist w ((γ : SL(2, ℝ)) • w) +
          dist ((γ : SL(2, ℝ)) • w) ((γ : SL(2, ℝ)) • z)) :=
        add_le_add (le_refl _) (dist_triangle _ _ _)
      _ = _ := by rw [(isometry_smul ℍ (γ : SL(2, ℝ))).dist_eq]; ring
  change dist z ((γ : SL(2, ℝ)) • z) ≤ R + 2
  change dist w ((γ : SL(2, ℝ)) • w) ≤ R at hw
  rw [dist_comm w z] at hmove
  linarith

/-- A conjugacy class of actual matrices, retaining every actual conjugate
while discarding duplicate conjugators. -/
def deckConjugates (Γ : Subgroup SL(2, ℝ)) (γ : Γ) : Set Γ :=
  Set.range (fun a : Γ => a * γ * a⁻¹)

/-- The projected closed sublevel set of one genuine deck displacement. -/
def closedDisplacementImage (Γ : Subgroup SL(2, ℝ)) (γ : Γ) (R : ℝ) :
    Set (OrbitSurface Γ) :=
  OrbitSurface.projection Γ '' {z : ℍ | dist z ((γ : SL(2, ℝ)) • z) ≤ R}

theorem preimage_closedDisplacementImage (Γ : Subgroup SL(2, ℝ)) (γ : Γ) (R : ℝ) :
    OrbitSurface.projection Γ ⁻¹' closedDisplacementImage Γ γ R =
      ⋃ η : deckConjugates Γ γ, {z : ℍ | dist z ((η.val : SL(2, ℝ)) • z) ≤ R} := by
  ext z
  constructor
  · rintro ⟨w, hw, heq⟩
    change dist w ((γ : SL(2, ℝ)) • w) ≤ R at hw
    obtain ⟨a, ha⟩ := (OrbitSurface.projection_eq_iff Γ w z).mp heq
    refine Set.mem_iUnion.mpr ⟨⟨a * γ * a⁻¹, ⟨a, rfl⟩⟩, ?_⟩
    change a • w = z at ha
    rw [← ha]
    change dist ((a : SL(2, ℝ)) • w)
      ((((a : SL(2, ℝ)) * (γ : SL(2, ℝ)) * (a : SL(2, ℝ))⁻¹)) •
        ((a : SL(2, ℝ)) • w)) ≤ R
    simpa only [mul_smul, inv_smul_smul, (isometry_smul ℍ (a : SL(2, ℝ))).dist_eq] using hw
  · intro hz
    obtain ⟨⟨η, a, rfl⟩, hη⟩ := Set.mem_iUnion.mp hz
    change dist z ((((a : SL(2, ℝ)) * (γ : SL(2, ℝ)) * (a : SL(2, ℝ))⁻¹)) • z) ≤ R at hη
    refine ⟨(a : SL(2, ℝ))⁻¹ • z, ?_, ?_⟩
    · change dist ((a : SL(2, ℝ))⁻¹ • z)
        ((γ : SL(2, ℝ)) • ((a : SL(2, ℝ))⁻¹ • z)) ≤ R
      have hd := (isometry_smul ℍ (a : SL(2, ℝ))).dist_eq
        ((a : SL(2, ℝ))⁻¹ • z) ((γ : SL(2, ℝ)) • ((a : SL(2, ℝ))⁻¹ • z))
      rw [← hd]
      simpa only [mul_smul, smul_inv_smul] using hη
    · exact OrbitSurface.projection_smul Γ a⁻¹ z

/-- Actual conjugate sublevels are locally finite, hence their projected
closed sublevel is closed in the same original quotient surface. -/
theorem isClosed_closedDisplacementImage (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] (γ : Γ) (R : ℝ) : IsClosed (closedDisplacementImage Γ γ R) := by
  have hq := (OrbitSurface.isOpenQuotientMap_projection Γ).isQuotientMap
  apply hq.isCoinducing.isClosed_preimage.mp
  rw [preimage_closedDisplacementImage]
  apply ((locallyFinite_deckDisplacementSublevels Γ R).comp_injective
    (g := fun η : deckConjugates Γ γ => η.val) Subtype.val_injective).isClosed_iUnion
  intro η
  exact isClosed_le (continuous_id.dist (isometry_smul ℍ (η.val : SL(2, ℝ))).continuous)
    continuous_const

end WP.Geometry.HyperbolicCusps
