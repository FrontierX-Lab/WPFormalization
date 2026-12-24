import Papers.WP.Proof.Geometry.HyperbolicAxis
import Mathlib.Topology.Homotopy.Lifting

noncomputable section
open scoped UpperHalfPlane MatrixGroups
open Set
namespace WP.Geometry.HyperbolicModel.FreeLoops
variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Local isometries of the existing quotient control endpoint displacement
of every continuous lifted curve by the original downstairs metric variation. -/
theorem edist_le_projected_variation (F : C(unitInterval, ℍ)) :
    edist (F 0) (F 1) ≤ eVariationOn (OrbitSurface.projection Γ ∘ F) univ := by
  choose r hr hi using OrbitSurface.exists_ball_projection_isometry Γ
  let c (z : ℍ) : Set unitInterval := F ⁻¹' Metric.ball z (r z)
  have hcopen (z : ℍ) : IsOpen (c z) := Metric.isOpen_ball.preimage F.continuous
  have hccover : univ ⊆ ⋃ z, c z := by
    intro t _
    exact mem_iUnion.mpr ⟨F t, by simpa [c] using hr (F t)⟩
  obtain ⟨t, ht0, htmono, ⟨m, htm⟩, htcover⟩ :=
    exists_monotone_Icc_subset_open_cover_Icc (by norm_num : (0 : ℝ) ≤ 1) hcopen hccover
  have htstep (i : ℕ) :
      edist (F (t i)) (F (t (i + 1))) =
        edist (OrbitSurface.projection Γ (F (t (i + 1))))
          (OrbitSurface.projection Γ (F (t i))) := by
    obtain ⟨z, hz⟩ := htcover i
    have hleft : F (t i) ∈ Metric.ball z (r z) :=
      hz (show t i ∈ Icc (t i) (t (i + 1)) from ⟨le_rfl, htmono (Nat.le_succ i)⟩)
    have hright : F (t (i + 1)) ∈ Metric.ball z (r z) :=
      hz (show t (i + 1) ∈ Icc (t i) (t (i + 1)) from
        ⟨htmono (Nat.le_succ i), le_rfl⟩)
    exact (edist_comm _ _).trans ((hi z).edist_eq ⟨_, hright⟩ ⟨_, hleft⟩).symm
  calc
    edist (F 0) (F 1) = edist (F (t 0)) (F (t m)) := by
      rw [show t 0 = 0 from Subtype.ext ht0, show t m = 1 from Subtype.ext (htm m le_rfl)]
    _ ≤ ∑ i ∈ Finset.range m, edist (F (t i)) (F (t (i + 1))) :=
      edist_le_range_sum_edist (F ∘ t) m
    _ = ∑ i ∈ Finset.range m,
        edist (OrbitSurface.projection Γ (F (t (i + 1))))
          (OrbitSurface.projection Γ (F (t i))) := by simp_rw [htstep]
    _ ≤ eVariationOn (OrbitSurface.projection Γ ∘ F) univ := by
      simpa only [Function.comp_apply] using eVariationOn.sum_le
        (f := OrbitSurface.projection Γ ∘ F) (n := m) htmono (fun _ => mem_univ _)

/-- Lift a continuous family of closed parameter curves, keeping the actual
deck endpoint fixed while the basepoint moves. -/
theorem exists_endpoint_preserving_homotopy_lift
    (H : C(unitInterval × unitInterval, OrbitSurface Γ))
    (hclosed : ∀ t : unitInterval, H (t, 0) = H (t, 1))
    (F : C(unitInterval, ℍ))
    (hzero : ∀ s : unitInterval, H (0, s) = OrbitSurface.projection Γ (F s))
    (γ : Γ) (hγ : F 1 = (γ : SL(2, ℝ)) • F 0) :
    ∃ G : C(unitInterval, ℍ), (∀ s, OrbitSurface.projection Γ (G s) = H (1, s)) ∧
      G 1 = (γ : SL(2, ℝ)) • G 0 := by
  let cov := OrbitSurface.projection_isCoveringMap Γ
  let K := cov.liftHomotopy H F hzero
  have hK (t s : unitInterval) : OrbitSurface.projection Γ (K (t, s)) = H (t, s) :=
    congrFun (cov.liftHomotopy_lifts H F hzero) (t, s)
  have hKzero (s : unitInterval) : K (0, s) = F s := cov.liftHomotopy_zero _ _ _ s
  have hends : (fun t : unitInterval => K (t, 1)) =
      (fun t : unitInterval => (γ : SL(2, ℝ)) • K (t, 0)) := by
    have hc : OrbitSurface.projection Γ ∘ (fun t : unitInterval => K (t, 1)) =
        OrbitSurface.projection Γ ∘ (fun t : unitInterval => (γ : SL(2, ℝ)) • K (t, 0)) := by
      funext t
      change OrbitSurface.projection Γ (K (t, 1)) =
        OrbitSurface.projection Γ ((γ : SL(2, ℝ)) • K (t, 0))
      exact (hK t 1).trans ((hclosed t).symm.trans
        ((hK t 0).symm.trans (OrbitSurface.projection_smul Γ γ (K (t, 0))).symm))
    apply cov.eq_of_comp_eq
      (K.continuous.comp (continuous_id.prodMk continuous_const))
      ((isometry_smul ℍ (γ : SL(2, ℝ))).continuous.comp
        (K.continuous.comp (continuous_id.prodMk continuous_const))) hc 0
    change K (0, 1) = (γ : SL(2, ℝ)) • K (0, 0)
    rw [hKzero, hKzero]
    exact hγ
  exact ⟨⟨fun s => K (1, s), K.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    fun s => hK 1 s, congrFun hends 1⟩

/-- Comparing any two endpoint lifts of a closed homotopy gives actual deck
conjugacy, with the conjugator determined by the starting-point fiber. -/
theorem conjugate_of_closed_homotopy
    (H : C(unitInterval × unitInterval, OrbitSurface Γ))
    (hclosed : ∀ t : unitInterval, H (t, 0) = H (t, 1))
    (F G : C(unitInterval, ℍ))
    (hzero : ∀ s : unitInterval, H (0, s) = OrbitSurface.projection Γ (F s))
    (hone : ∀ s : unitInterval, OrbitSurface.projection Γ (G s) = H (1, s))
    (γ δ : Γ) (hγ : F 1 = (γ : SL(2, ℝ)) • F 0)
    (hδ : G 1 = (δ : SL(2, ℝ)) • G 0) : ∃ c : Γ, δ = c * γ * c⁻¹ := by
  obtain ⟨G', hG', hγ'⟩ := exists_endpoint_preserving_homotopy_lift Γ H hclosed F hzero γ hγ
  have hstart : OrbitSurface.projection Γ (G' 0) = OrbitSurface.projection Γ (G 0) :=
    (hG' 0).trans (hone 0).symm
  obtain ⟨c, hc⟩ := (OrbitSurface.projection_eq_iff Γ _ _).mp hstart
  change (c : SL(2, ℝ)) • G' 0 = G 0 at hc
  have heq : (fun t : unitInterval => (c : SL(2, ℝ)) • G' t) = G := by
    have hcomp : OrbitSurface.projection Γ ∘ (fun t : unitInterval => (c : SL(2, ℝ)) • G' t) =
        OrbitSurface.projection Γ ∘ G := by
      funext t
      exact (OrbitSurface.projection_smul Γ c (G' t)).trans ((hG' t).trans (hone t).symm)
    exact (OrbitSurface.projection_isCoveringMap Γ).eq_of_comp_eq
      ((isometry_smul ℍ (c : SL(2, ℝ))).continuous.comp G'.continuous)
      G.continuous hcomp 0 hc
  have hmul : δ * c = c * γ := by
    apply IsCancelSMul.right_cancel _ _ (G' 0)
    change ((δ : SL(2, ℝ)) * (c : SL(2, ℝ))) • G' 0 =
      ((c : SL(2, ℝ)) * (γ : SL(2, ℝ))) • G' 0
    rw [mul_smul, mul_smul, hc, ← hδ, ← hγ']
    exact (congrFun heq 1).symm
  refine ⟨c, ?_⟩
  calc
    δ = δ * c * c⁻¹ := by group
    _ = c * γ * c⁻¹ := by rw [hmul]

/-- The explicit homotopy changing the parameter origin of a periodic map;
its intermediate maps remain closed at the two unit-interval endpoints. -/
def periodic_parameter_homotopy {X : Type*} [TopologicalSpace X]
    (a : ℝ → X) (ha : Continuous a) (P s : ℝ) (hperiod : Function.Periodic a P)
    (f g : C(unitInterval, X)) (hf : ∀ t : unitInterval, f t = a ((t : ℝ) * P))
    (hg : ∀ t : unitInterval, g t = a ((t : ℝ) * P + s)) :
    ContinuousMap.HomotopyWith f g (fun h => h 0 = h 1) where
  toFun p := a ((p.2 : ℝ) * P + (p.1 : ℝ) * s)
  continuous_toFun := ha.comp (by fun_prop)
  map_zero_left t := by simpa using (hf t).symm
  map_one_left t := by simpa using (hg t).symm
  prop' t := by
    change a ((0 : ℝ) * P + (t : ℝ) * s) = a ((1 : ℝ) * P + (t : ℝ) * s)
    simpa [add_comm] using (hperiod ((t : ℝ) * s)).symm

end WP.Geometry.HyperbolicModel.FreeLoops
