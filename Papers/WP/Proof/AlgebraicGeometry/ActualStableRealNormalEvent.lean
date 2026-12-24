import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalFirst
import Papers.WP.Proof.Geometry.ActualReflectionWordPingPong

/-! The first contact with a wall or with a previous point has a unique wall label. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.Geometry.HyperbolicGaps.Normal

open Filter Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups _root_.Topology
open WP.V5.Stage1.FermiCollar
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicCollar
open WP.Geometry.HyperbolicModel.ConvexDomain
variable {G : Subgroup SL(2, ℝ)} {U : Set ℍ} (hG : Invariant G U)
    (o : ℍ) (ho : o ∈ interior U) (i : BoundaryWall U)

def ray (s t : ℝ) := wallFrame U o ho i • fermiPoint t s

theorem ray_begin (s : ℝ) : ray o ho i s 0 ∈ i.val := by
  rw [← (wallFrame_spec U o ho i).1]
  exact ⟨s, by
    unfold ray conjugateAxis
    congr 1
    apply UpperHalfPlane.ext_re_im <;> simp [fermiPoint, axis]⟩

theorem ray_continuous : Continuous fun p : ℝ × ℝ => ray o ho i p.1 p.2 :=
  (isometry_smul ℍ (wallFrame U o ho i)).continuous.comp
    (fermiChart.symm.continuous.comp continuous_swap)

def move (g : G) := wallTranslate G U hG g

theorem move_mul (g k : G) (j : BoundaryWall U) :
    move hG (g * k) j = move hG g (move hG k j) := by
  apply Subtype.ext
  change (fun x : ℍ => ((g * k : G) : SL(2, ℝ)) • x) '' j.val =
    (fun x : ℍ => (g : SL(2, ℝ)) • x) '' ((fun x : ℍ => (k : SL(2, ℝ)) • x) '' j.val)
  rw [← image_comp]
  simp only [Function.comp_def, Subgroup.coe_mul, mul_smul]

theorem move_inv (g : G) (j : BoundaryWall U) :
    move hG g⁻¹ (move hG g j) = j := wallTranslate_inverse G U hG g j

theorem inverse_target (g : G) (j k : BoundaryWall U) (h : move hG g j ≠ k) :
    j ≠ move hG g⁻¹ k := by
  intro he
  apply h
  rw [he]
  simpa only [inv_inv] using move_inv hG g⁻¹ k

def event (j : BoundaryWall U) (s v : ℝ) : Prop :=
  i ≠ j ∧ 0 ≤ v ∧
    (ray o ho i s v ∈ j.val ∨
      ∃ g : G, move hG g i = j ∧ ∃ t : ℝ, 0 ≤ t ∧ t < v ∧ g • ray o ho i s t = ray o ho i s v)

theorem event_wall (hb : LocallyGeodesicBoundary U) (s v : ℝ)
    (j k : BoundaryWall U) (hj : event hG o ho i j s v) (hk : ray o ho i s v ∈ k.val)
    (h : j ≠ k) : ∃ l u, event hG o ho i l s u ∧ u < v := by
  rcases hj.2.2 with hj'|⟨g, hg, t, ht, htv, hgt⟩
  · exact False.elim (Set.disjoint_left.mp (boundaryWall_disjoint U hb j k h) hj' hk)
  refine ⟨move hG g⁻¹ k, t, ⟨inverse_target hG g i k (hg ▸ h), ht, Or.inl ?_⟩, htv⟩
  exact ⟨ray o ho i s v, hk, by rw [← hgt]; exact inv_smul_smul g _⟩

private theorem event_earlier (s t u : ℝ) (g k : G) (h : move hG g i ≠ move hG k i)
    (ht : 0 ≤ t) (hu : t ≤ u) (he : g • ray o ho i s t = k • ray o ho i s u)
    [IsCancelSMul G ℍ] : ∃ l, event hG o ho i l s u := by
  have htu : t < u := by
    apply lt_of_le_of_ne hu
    rintro rfl
    exact h (congrArg (fun a => move hG a i) (IsCancelSMul.right_cancel _ _ _ he))
  have hn := inverse_target hG k i _ (Ne.symm h)
  rw [← move_mul] at hn
  exact ⟨_, hn, ht.trans hu, Or.inr
    ⟨k⁻¹ * g, rfl, t, ht, htu, by rw [mul_smul, he, inv_smul_smul]⟩⟩

theorem event_separates [IsCancelSMul G ℍ] (hb : LocallyGeodesicBoundary U)
    (j k : BoundaryWall U) (s v : ℝ)
    (hj : event hG o ho i j s v) (hk : event hG o ho i k s v)
    (h : j ≠ k) : ∃ l u, event hG o ho i l s u ∧ u < v := by
  rcases hj.2.2 with h'|⟨g, rfl, t, ht, htv, hgt⟩
  · exact event_wall hG o ho i hb s v _ _ hk h' h.symm
  rcases hk.2.2 with h'|⟨k, rfl, u, hu, huv, hku⟩
  · exact event_wall hG o ho i hb s v _ _ hj h' h
  rcases le_total t u with htu|htu
  · obtain ⟨l, hl⟩ := event_earlier hG o ho i s t u g k h ht htu (hgt.trans hku.symm)
    exact ⟨l, u, hl, huv⟩
  obtain ⟨l, hl⟩ := event_earlier hG o ho i s u t k g h.symm hu htu (hku.trans hgt.symm)
  exact ⟨l, t, hl, htv⟩

end WP.Geometry.HyperbolicGaps.Normal
