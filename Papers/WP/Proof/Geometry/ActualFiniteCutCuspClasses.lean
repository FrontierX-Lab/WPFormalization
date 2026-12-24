import Papers.WP.Proof.Geometry.ActualFiniteCutCuspSeparation
import Mathlib.SetTheory.Cardinal.Finite

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge ConvexDomain WP.Geometry.HyperbolicCusps

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)
include hz

/-- An internally chosen positive depth for all actual parabolics of this same piece. -/
def finiteCutCuspDepth : ℝ := (exists_uniform_piece_cusp_depth Δ F z hz).choose

lemma finiteCutCuspDepth_pos : 0 < finiteCutCuspDepth Δ F z hz :=
  (exists_uniform_piece_cusp_depth Δ F z hz).choose_spec.1

lemma finiteCutCuspDepth_lt_quarter : finiteCutCuspDepth Δ F z hz < 1 / 4 :=
  (exists_uniform_piece_cusp_depth Δ F z hz).choose_spec.2.1

theorem finiteCutCuspRegion_inside (γ : pieceGroup Δ F z) (hne : γ ≠ 1)
    (ht : |Matrix.trace (γ : SL(2, ℝ)).val| = 2) :
    (displacementRegion γ (finiteCutCuspDepth Δ F z hz)).Nonempty ∧
      displacementRegion γ (finiteCutCuspDepth Δ F z hz) ⊆ cutComponent Δ F z :=
  (exists_uniform_piece_cusp_depth Δ F z hz).choose_spec.2.2 γ hne ht

/-- Every ambient centralizer element actually preserves this component: its action
preserves the genuine nonempty deep parabolic horoball already proved to lie in U. -/
theorem parabolic_centralizer_mem_pieceGroup (γ : pieceGroup Δ F z) (hne : γ ≠ 1)
    (ht : |Matrix.trace (γ : SL(2, ℝ)).val| = 2) (δ : Δ)
    (hc : Commute (δ : SL(2, ℝ)) (γ : SL(2, ℝ))) :
    (δ : SL(2, ℝ)) ∈ pieceGroup Δ F z := by
  obtain ⟨⟨x, hx⟩, hsub⟩ := finiteCutCuspRegion_inside Δ F z hz γ hne ht
  have hδx : (δ : SL(2, ℝ)) • x ∈
      displacementRegion γ (finiteCutCuspDepth Δ F z hz) := by
    change dist ((δ : SL(2, ℝ)) • x)
      ((γ : SL(2, ℝ)) • ((δ : SL(2, ℝ)) • x)) < _
    rw [← mul_smul, ← hc.eq, mul_smul, (isometry_smul ℍ (δ : SL(2, ℝ))).dist_eq]
    exact hx
  exact Subgroup.mem_map.mpr ⟨δ,
    mem_pieceStabilizer_of_point Δ F z δ x (hsub hx) (hsub hδx), rfl⟩

/-- In particular every original ambient parabolic root belongs to the SAME piece group. -/
theorem parabolic_root_mem_pieceGroup (γ : pieceGroup Δ F z) (hne : γ ≠ 1)
    (ht : |Matrix.trace (γ : SL(2, ℝ)).val| = 2) (δ : Δ) (m : ℕ)
    (hroot : (δ : SL(2, ℝ)) ^ m = (γ : SL(2, ℝ))) :
    (δ : SL(2, ℝ)) ∈ pieceGroup Δ F z := by
  apply parabolic_centralizer_mem_pieceGroup Δ F z hz γ hne ht δ
  rw [← hroot]
  exact (Commute.refl _).pow_right m

/-- Primitive piece parabolics remain primitive in the original ambient group.
No root-closure or cusp-completeness hypothesis is supplied. -/
def promotePieceParabolic (γ : primitiveParabolics (pieceGroup Δ F z)) :
    primitiveParabolics Δ :=
  ⟨⟨γ.val.val, pieceGroup_le Δ F z γ.val.property⟩, by
    refine ⟨?_, γ.property.2.1, ?_⟩
    · intro h
      exact γ.property.1 (Subtype.ext (congrArg (fun a : Δ => a.val) h))
    · intro δ m hm he
      have hr : (δ : SL(2, ℝ)) ^ m = (γ.val : SL(2, ℝ)) :=
        congrArg (fun a : Δ => a.val) he
      have hδ := parabolic_root_mem_pieceGroup Δ F z hz γ.val γ.property.1 γ.property.2.1 δ m hr
      exact γ.property.2.2 ⟨δ.val, hδ⟩ m hm (Subtype.ext hr)⟩

omit hz [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] in
/-- The specified actual conjugator transports the entire genuine horoball,
including orientation reversal, rather than merely a chosen projected region. -/
lemma displacementRegion_conjugator (g h a : SL(2, ℝ)) (e : ℝ)
    (hr : h = a * g * a⁻¹ ∨ h = a * g⁻¹ * a⁻¹)
    (x : ℍ) (hx : x ∈ displacementRegion g e) : a • x ∈ displacementRegion h e := by
  rcases hr with rfl | rfl
  · change dist (a • x) ((a * g * a⁻¹) • (a • x)) < _
    change dist x (g • x) < 2 * e at hx
    simpa only [mul_smul, inv_smul_smul, (isometry_smul ℍ a).dist_eq] using hx
  · have hi : x ∈ displacementRegion g⁻¹ e := by rwa [displacementRegion_inv]
    change dist (a • x) ((a * g⁻¹ * a⁻¹) • (a • x)) < _
    change dist x (g⁻¹ • x) < 2 * e at hi
    simpa only [mul_smul, inv_smul_smul, (isometry_smul ℍ a).dist_eq] using hi

/-- Any original ambient cusp conjugator between two piece parabolics belongs
to the piece group; both actual deep horoballs lie in the same U. -/
theorem parabolic_conjugator_mem_pieceGroup
    (γ η : pieceGroup Δ F z) (hγ : γ ≠ 1)
    (htγ : |Matrix.trace (γ : SL(2, ℝ)).val| = 2) (hη : η ≠ 1)
    (htη : |Matrix.trace (η : SL(2, ℝ)).val| = 2) (a : Δ)
    (hr : (η : SL(2, ℝ)) = a.val * γ.val * a.val⁻¹ ∨
      (η : SL(2, ℝ)) = a.val * γ.val⁻¹ * a.val⁻¹) :
    (a : SL(2, ℝ)) ∈ pieceGroup Δ F z := by
  obtain ⟨⟨x, hx⟩, hsubγ⟩ := finiteCutCuspRegion_inside Δ F z hz γ hγ htγ
  have hsubη := (finiteCutCuspRegion_inside Δ F z hz η hη htη).2
  have hax := displacementRegion_conjugator γ η a _ hr x hx
  exact Subgroup.mem_map.mpr ⟨a,
    mem_pieceStabilizer_of_point Δ F z a x (hsubγ hx) (hsubη hax), rfl⟩

/-- The actual ambient unoriented primitive conjugacy relation reflects to Γ_U. -/
theorem pieceParabolic_conjugacy_reflects
    (γ η : primitiveParabolics (pieceGroup Δ F z))
    (hr : ∃ a : Δ,
      (promotePieceParabolic Δ F z hz η).val =
        a * (promotePieceParabolic Δ F z hz γ).val * a⁻¹ ∨
      (promotePieceParabolic Δ F z hz η).val =
        a * (promotePieceParabolic Δ F z hz γ).val⁻¹ * a⁻¹) :
    ∃ a : pieceGroup Δ F z, η.val = a * γ.val * a⁻¹ ∨ η.val = a * γ.val⁻¹ * a⁻¹ := by
  obtain ⟨a, ha⟩ := hr
  have hSL : (η.val : SL(2, ℝ)) = a.val * γ.val.val * a.val⁻¹ ∨
      (η.val : SL(2, ℝ)) = a.val * γ.val.val⁻¹ * a.val⁻¹ := by
    rcases ha with h | h
    · exact Or.inl (congrArg (fun b : Δ => b.val) h)
    · exact Or.inr (congrArg (fun b : Δ => b.val) h)
  have hm := parabolic_conjugator_mem_pieceGroup Δ F z hz γ.val η.val
    γ.property.1 γ.property.2.1 η.property.1 η.property.2.1 a hSL
  refine ⟨⟨a.val, hm⟩, ?_⟩
  rcases hSL with h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Subtype.ext h)

/-- The honest cusp-class map is induced by the same primitive matrices' inclusion. -/
def finiteCutCuspClassMap : ParabolicCuspClass (pieceGroup Δ F z) → ParabolicCuspClass Δ :=
  Quotient.map (promotePieceParabolic Δ F z hz) (by
    intro γ η h
    obtain ⟨a, ha⟩ := (cuspRegion_eq_iff_conjugate_or_inverse (pieceGroup Δ F z)
      (1 / 4) (by norm_num) (by norm_num) γ.val η.val γ.property η.property).mp h
    apply cuspRegion_eq_of_conjugate_or_inverse Δ (1 / 4)
      (promotePieceParabolic Δ F z hz γ).val (promotePieceParabolic Δ F z hz η).val
    refine ⟨⟨a.val, pieceGroup_le Δ F z a.property⟩, ?_⟩
    rcases ha with ha | ha
    · exact Or.inl (Subtype.ext (congrArg (fun a : pieceGroup Δ F z => a.val) ha))
    · exact Or.inr (Subtype.ext (congrArg (fun a : pieceGroup Δ F z => a.val) ha)))

/-- Distinct intrinsic cusps never merge in the ambient quotient, in contrast
to the two intrinsic boundary circles that can project to one cut geodesic. -/
theorem finiteCutCuspClassMap_injective : Function.Injective (finiteCutCuspClassMap Δ F z hz) := by
  intro c d
  refine Quotient.inductionOn₂ c d ?_
  intro γ η he
  apply (parabolicCuspClass_eq_iff (pieceGroup Δ F z) γ η).mpr
  apply pieceParabolic_conjugacy_reflects Δ F z hz γ η
  exact (parabolicCuspClass_eq_iff Δ (promotePieceParabolic Δ F z hz γ)
    (promotePieceParabolic Δ F z hz η)).mp he

/-- Only the original ambient finite area is used to prove finiteness of piece cusps. -/
theorem finite_finiteCutCuspClasses (hf : OrbitSurface.area Δ univ ≠ ⊤) :
    Finite (ParabolicCuspClass (pieceGroup Δ F z)) := by
  have := finite_parabolicCuspClass Δ hf
  exact Finite.of_injective (finiteCutCuspClassMap Δ F z hz)
    (finiteCutCuspClassMap_injective Δ F z hz)

/-- Actual cusp-class count, bounded by the true original ambient cusp count. -/
theorem finiteCutCusp_count_le (hf : OrbitSurface.area Δ univ ≠ ⊤) :
    Nat.card (ParabolicCuspClass (pieceGroup Δ F z)) ≤ Nat.card (ParabolicCuspClass Δ) := by
  have := finite_parabolicCuspClass Δ hf
  exact Nat.card_le_card_of_injective (finiteCutCuspClassMap Δ F z hz)
    (finiteCutCuspClassMap_injective Δ F z hz)

end WP.Geometry.HyperbolicModel.FiniteCut
