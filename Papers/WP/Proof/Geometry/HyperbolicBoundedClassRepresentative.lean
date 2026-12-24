import Papers.WP.Proof.Geometry.HyperbolicBoundedDeckElements

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric
open WP.External.HyperbolicPacking

namespace WP.Geometry.HyperbolicModel.FreeLoops

open Axial Axial.Classification PrimitiveAxisBridge

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- A short actual primitive geodesic meeting a fixed-radius ball has an
actual conjugate deck representative with bounded displacement at the ball
center upstairs. The bound is the geometric `L + 2 R`, not an assumed
uniform bound on all group elements or a compact fundamental domain. -/
theorem exists_bounded_deck_of_class_meets_ball (z : ℍ) (L R : ℝ)
    (c : Classes.Primitive Γ) (hL : Classes.length Γ c ≤ L)
    (hmeet : (Classes.trace Γ c ∩ closedBall (OrbitSurface.projection Γ z) R).Nonempty) :
    ∃ γ : Γ, dist z ((γ : SL(2, ℝ)) • z) ≤ L + 2 * R ∧
      ∃ hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|,
      ∃ hpγ : ∀ a : Γ, ∀ m : ℕ, 2 ≤ m → a ^ m ≠ γ,
        Classes.classOf Γ (primitiveAxis Γ γ hγ hpγ) = c := by
  let u := Classes.representative Γ c
  let δ := (deckEquiv Γ).symm u.deck
  have hud : u.deck = deckEquiv Γ δ := ((deckEquiv Γ).apply_symm_apply u.deck).symm
  have hδ : 2 < |Matrix.trace (δ : SL(2, ℝ)).val| := representedAxis_hyperbolic Γ u δ hud
  have hpδ : ∀ a : Γ, ∀ m : ℕ, 2 ≤ m → a ^ m ≠ δ := by
    intro a m hm he
    apply u.primitive (deckEquiv Γ a) m hm
    rw [← map_pow, he, ← hud]
  have htrans (t : ℝ) : (δ : SL(2, ℝ)) • u.axis t = u.axis (t + u.period) := by
    have h := u.translates t
    rw [hud, deckEquiv_apply] at h
    exact h
  obtain ⟨x, hx, hxball⟩ := hmeet
  obtain ⟨a, ⟨t, rfl⟩, hax⟩ := hx
  have hximage : x ∈ OrbitSurface.projection Γ '' closedBall z R := by
    rw [OrbitSurface.image_closedBall_projection]
    exact hxball
  obtain ⟨w, hw, hwx⟩ := hximage
  have heq : OrbitSurface.projection Γ (u.axis t) = OrbitSurface.projection Γ w := hax.trans hwx.symm
  obtain ⟨b, hb⟩ := (OrbitSurface.projection_eq_iff Γ _ _).mp heq
  have hbw : w = (b : SL(2, ℝ)) • u.axis t := hb.symm
  let γ : Γ := b * δ * b⁻¹
  have hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val| := by
    change 2 < |Matrix.trace ((b : SL(2, ℝ)) * δ * (b : SL(2, ℝ))⁻¹).val|
    rw [trace_conjugate]
    exact hδ
  have hpγ := primitive_of_conjugate b δ hpδ
  have hmove : (γ : SL(2, ℝ)) • w = (b : SL(2, ℝ)) • u.axis (t + u.period) := by
    rw [hbw]
    change ((b : SL(2, ℝ)) * δ * (b : SL(2, ℝ))⁻¹) • ((b : SL(2, ℝ)) • u.axis t) = _
    rw [mul_smul, mul_smul, inv_smul_smul, htrans]
  have hdisp : dist w ((γ : SL(2, ℝ)) • w) = u.period := by
    rw [hmove, hbw, (isometry_smul ℍ (b : SL(2, ℝ))).dist_eq, u.isometry.dist_eq,
      Real.dist_eq, show t - (t + u.period) = -u.period from by ring, abs_neg,
      abs_of_pos u.period_pos]
  have hwz : dist w z ≤ R := hw
  have hzw : dist z w ≤ R := by simpa only [dist_comm] using hwz
  have hbound : dist z ((γ : SL(2, ℝ)) • z) ≤ L + 2 * R := by
    have h1 := dist_triangle z w ((γ : SL(2, ℝ)) • z)
    have h2 := dist_triangle w ((γ : SL(2, ℝ)) • w) ((γ : SL(2, ℝ)) • z)
    rw [hdisp, (isometry_smul ℍ (γ : SL(2, ℝ))).dist_eq] at h2
    have hP : u.period ≤ L := hL
    linarith only [h1, h2, hP, hwz, hzw]
  refine ⟨γ, hbound, hγ, hpγ, ?_⟩
  have hclass : Classes.classOf Γ u = Classes.classOf Γ (primitiveAxis Γ γ hγ hpγ) := by
    apply (Classes.class_eq_iff Γ _ _).mpr
    refine ⟨deckEquiv Γ b, Or.inl ?_⟩
    change deckEquiv Γ γ = deckEquiv Γ b * u.deck * (deckEquiv Γ b)⁻¹
    rw [hud]
    exact (deckEquiv Γ).map_mul (b * δ) b⁻¹ |>.trans (by rw [map_mul, map_inv])
  exact hclass.symm.trans (Classes.class_representative Γ c)

end WP.Geometry.HyperbolicModel.FreeLoops
