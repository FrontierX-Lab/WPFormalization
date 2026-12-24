import Papers.WP.Proof.Geometry.ActualFilledNormal.OldWindowDecks
import Papers.WP.Proof.Geometry.CuspClassDeformations
import Papers.WP.Proof.Geometry.ParabolicClosedHeight

/-! True closed cusp-class tails on arbitrary complete quotients are read from actual primitive short
parabolics of the same local lift of an old ball. The closed threshold
keeps the original horocycle in the observation. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.ActualFilledNormal
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCompactCore
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicMargulis

variable (Γ Δ : Subgroup SL(2, ℝ))
  [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

/-- A point in a closed original cusp is detected by its actual primitive
parabolic class and the physical displacement at its given lift. -/
theorem old_point_mem_closed_cuspClass_iff (c : ParabolicCuspClass Γ) (z : ℍ)
    (e : ℝ) (he : 0 < e) :
    OrbitSurface.projection Γ z ∈ closure (cuspClassRegionAt Γ e c) ↔
      ∃ a : primitiveParabolics Γ,
        Quotient.mk (parabolicCuspSetoid Γ) a = c ∧
        dist z (a.val • z) ≤ 2*e := by
  let g := cuspClassPrimitive Γ c
  have hLabel : c = Quotient.mk (parabolicCuspSetoid Γ) g := (Quotient.out_eq c).symm
  have hClosed : closure (cuspClassRegionAt Γ e c) =
      WP.Geometry.HyperbolicCompactCore.closedDisplacementImage Γ g.val (2*e) := by
    rw [cuspClassRegionAt_representative]
    exact closure_cuspRegion Γ g.val (cuspClassFrame Γ c) (cuspClassShift Γ c)
      (cuspClassFrame_form Γ c) (cuspClassShift_ne_zero Γ c) e he
  rw [hClosed]
  constructor
  · rintro ⟨w,hw,hProj⟩
    obtain ⟨b,hb⟩ := (OrbitSurface.projection_eq_iff Γ w z).mp hProj
    let a : Γ := b*g.val*b⁻¹
    have ha : a ∈ primitiveParabolics Γ := by
      refine ⟨?_,?_,primitive_conjugate b g.val g.property.2.2⟩
      · intro h
        apply g.property.1
        exact (MulAut.conj b).injective (by simpa [a,MulAut.conj_apply] using h)
      · change |Matrix.trace ((a : SL(2,ℝ)).val)| = 2
        have h := trace_conjugate (g.val : SL(2,ℝ)) (b : SL(2,ℝ))
        change Matrix.trace (a : SL(2,ℝ)).val = Matrix.trace (g.val : SL(2,ℝ)).val at h
        rw [h]
        exact g.property.2.1
    let a' : primitiveParabolics Γ := ⟨a,ha⟩
    refine ⟨a',?_,?_⟩
    · rw [hLabel]
      exact ((parabolicCuspClass_eq_iff Γ g a').mpr ⟨b,Or.inl rfl⟩).symm
    · change dist w (g.val • w) ≤ 2*e at hw
      change dist z (a • z) ≤ 2*e
      rw [← hb]
      simpa only [a,mul_smul,inv_smul_smul,(OrbitSurface.isometry_action Γ b).dist_eq] using hw
  · rintro ⟨a,ha,hd⟩
    rw [hLabel] at ha
    obtain ⟨b,h⟩ := (parabolicCuspClass_eq_iff Γ a g).mp ha
    rcases h with h | h
    · rw [h,closedDisplacementImage_conjugate]
      exact ⟨z,hd,rfl⟩
    · rw [h,closedDisplacementImage_conjugate,closedDisplacementImage_inv]
      exact ⟨z,hd,rfl⟩


/-- The same old local lift transports any visible original cusp and its
actual primitive between complete quotients, regardless of their area. -/
theorem old_window_visible_cuspClass_transport
    (E : ℍ ≃ᵢ ℍ) (o : ℍ) (s : ℝ)
    (hFwd : ∀ a : Γ, dist (a • o) o < s →
      ∃ b : Δ, ∀ z : ℍ, E (a • z) = b • E z)
    (hBack : ∀ b : Δ, dist (b • E o) (E o) < s →
      ∃ a : Γ, ∀ z : ℍ, E (a • z) = b • E z)
    (z : ℍ) (e : ℝ) (he : 0 < e) (hBudget : 2 * dist z o + 2*e < s)
    (c : ParabolicCuspClass Γ)
    (hc : OrbitSurface.projection Γ z ∈ closure (cuspClassRegionAt Γ e c)) :
    ∃ (a : primitiveParabolics Γ) (b : primitiveParabolics Δ),
      Quotient.mk (parabolicCuspSetoid Γ) a = c ∧
      (∀ y : ℍ, E (a.val • y) = b.val • E y) ∧
      dist z (a.val • z) ≤ 2*e ∧
      OrbitSurface.projection Δ (E z) ∈
        closure (cuspClassRegionAt Δ e (Quotient.mk (parabolicCuspSetoid Δ) b)) := by
  obtain ⟨a,ha,hDist⟩ := (old_point_mem_closed_cuspClass_iff Γ c z e he).mp hc
  have hA : dist (a.val • o) o < s := by
    have h₁ := dist_triangle (a.val • o) (a.val • z) o
    have h₂ := dist_triangle (a.val • z) z o
    rw [(OrbitSurface.isometry_action Γ a.val).dist_eq,dist_comm o z] at h₁
    rw [dist_comm (a.val • z) z] at h₂
    linarith
  obtain ⟨b,hAct,hbNe,hbPrim,_⟩ := old_window_primitive_deck_transport Γ Δ
    E o s hFwd hBack a.val hA a.property.1 a.property.2.2
  have hTrace : |Matrix.trace (b : SL(2,ℝ)).val| = 2 := by
    apply le_antisymm ?_ (abs_trace_ge_two_of_mem Δ b b.property)
    apply le_of_not_gt
    intro h
    have h' := (hyperbolic_trace_eq_of_isometric_action E (a.val : SL(2,ℝ)) (b : SL(2,ℝ)) hAct).mpr h
    rw [a.property.2.1] at h'
    exact (lt_irrefl _ h')
  let b' : primitiveParabolics Δ := ⟨b,hbNe,hTrace,hbPrim⟩
  refine ⟨a,b',ha,hAct,hDist,(old_point_mem_closed_cuspClass_iff Δ _ (E z) e he).mpr
    ⟨b',rfl,?_⟩⟩
  change dist (E z) (b • E z) ≤ _
  rwa [← hAct z,E.dist_eq]

end WP.V5.Spectral.ActualFilledNormal
